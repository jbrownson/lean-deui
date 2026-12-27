// deui's text, native (HarfBuzz)
// ==============================
//
// How wide text is, and the outlines to draw it by: the effects under
// Deui/Font.lean, and what the screen draws text from. HarfBuzz shapes
// the text, which is to say picks the glyphs and places them, and gives
// each glyph's outline. It's opened with dlopen on first use; only its
// header is needed to build.
//
// Noto Sans, Noto Sans Mono and Noto Sans Semibold are part of
// the program: their files are assembled into it (see lakefile.lean). So
// the width of a text is a function of the text, and Lean calls it as one.
//
// A character one font lacks falls back to a regular face if it has it: Noto Sans
// has no arrows, and Noto Sans Mono does.
//
// Where a caret can stand, where words are and where lines may break is
// ICU's to say (its break iterators follow Unicode's rules), in the
// root locale, so that too is a function of the text. ICU is opened with
// dlopen on first use, the version whose headers this was built with.
//
// One thread at a time: a lock is held while HarfBuzz or ICU works.

#include <lean/lean.h>
#include <dlfcn.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <harfbuzz/hb.h>
#include <unicode/ubrk.h>
#include <unicode/utext.h>
#include "text.h"

// The fonts' files, assembled in
// -------------------------------

#ifdef __APPLE__
#define DT_SECTION ".section __TEXT,__const\n"
#define DT_SYM(name) "_" name
#define DT_END ""
#else
#define DT_SECTION ".section .rodata\n"
#define DT_SYM(name) name
#define DT_END ".previous\n"
#endif

#define DT_EMBED(name, path)                                   \
  __asm__(DT_SECTION                                           \
          ".balign 16\n"                                       \
          ".global " DT_SYM(name) "\n"                         \
          DT_SYM(name) ":\n"                                   \
          ".incbin \"" path "\"\n"                             \
          ".global " DT_SYM(name "_end") "\n"                  \
          DT_SYM(name "_end") ":\n"                            \
          ".byte 0\n"                                          \
          DT_END);

DT_EMBED("deui_font_sans", DEUI_FONT_SANS)
DT_EMBED("deui_font_mono", DEUI_FONT_MONO)
DT_EMBED("deui_font_strong", DEUI_FONT_STRONG)

extern const char deui_font_sans[], deui_font_sans_end[];
extern const char deui_font_mono[], deui_font_mono_end[];
extern const char deui_font_strong[], deui_font_strong_end[];

// HarfBuzz, by dlopen
// -------------------

static __typeof__(hb_blob_create)* dt_hb_blob_create;
static __typeof__(hb_face_create)* dt_hb_face_create;
static __typeof__(hb_face_get_upem)* dt_hb_face_get_upem;
static __typeof__(hb_font_create)* dt_hb_font_create;
static __typeof__(hb_font_get_nominal_glyph)* dt_hb_font_get_nominal_glyph;
static __typeof__(hb_font_get_h_extents)* dt_hb_font_get_h_extents;
static __typeof__(hb_font_draw_glyph)* dt_hb_font_draw_glyph;
static __typeof__(hb_buffer_create)* dt_hb_buffer_create;
static __typeof__(hb_buffer_clear_contents)* dt_hb_buffer_clear_contents;
static __typeof__(hb_buffer_add_utf8)* dt_hb_buffer_add_utf8;
static __typeof__(hb_buffer_guess_segment_properties)* dt_hb_buffer_guess_segment_properties;
static __typeof__(hb_buffer_get_glyph_infos)* dt_hb_buffer_get_glyph_infos;
static __typeof__(hb_buffer_get_glyph_positions)* dt_hb_buffer_get_glyph_positions;
static __typeof__(hb_shape)* dt_hb_shape;
static __typeof__(hb_draw_funcs_create)* dt_hb_draw_funcs_create;
static __typeof__(hb_draw_funcs_set_move_to_func)* dt_hb_draw_funcs_set_move_to_func;
static __typeof__(hb_draw_funcs_set_line_to_func)* dt_hb_draw_funcs_set_line_to_func;
static __typeof__(hb_draw_funcs_set_quadratic_to_func)* dt_hb_draw_funcs_set_quadratic_to_func;
static __typeof__(hb_draw_funcs_set_cubic_to_func)* dt_hb_draw_funcs_set_cubic_to_func;
static __typeof__(hb_draw_funcs_set_close_path_func)* dt_hb_draw_funcs_set_close_path_func;

static struct {
  pthread_mutex_t  lock;
  bool             ready;
  hb_font_t*       font[3];
  float            upem[3];
  hb_buffer_t*     buffer;
  hb_draw_funcs_t* draw;
} dt = { PTHREAD_MUTEX_INITIALIZER, false, { NULL, NULL, NULL }, { 1000, 1000, 1000 }, NULL, NULL };

static void dt_die(const char* why) {
  fprintf(stderr, "text: %s\n", why);
  exit(1);
}

static void* dt_mem(void* p) {
  if (p == NULL) {
    dt_die("out of memory");
  }
  return p;
}

static void dt_move(hb_draw_funcs_t*, void*, hb_draw_state_t*, float, float, void*);
static void dt_line(hb_draw_funcs_t*, void*, hb_draw_state_t*, float, float, void*);
static void dt_quad(hb_draw_funcs_t*, void*, hb_draw_state_t*, float, float, float, float, void*);
static void dt_cubic(hb_draw_funcs_t*, void*, hb_draw_state_t*, float, float, float, float, float, float, void*);
static void dt_close(hb_draw_funcs_t*, void*, hb_draw_state_t*, void*);

// Opens HarfBuzz and the three fonts, once. Without them there's no text to
// lay out, and the program stops: the lock is held.
static void dt_ready(void) {
  if (dt.ready) {
    return;
  }
#ifdef __APPLE__
  void* lib = dlopen("libharfbuzz.0.dylib", RTLD_NOW | RTLD_GLOBAL);
  if (lib == NULL) dt_die("HarfBuzz (libharfbuzz.0.dylib) not found");
#else
  void* lib = dlopen("libharfbuzz.so.0", RTLD_NOW | RTLD_GLOBAL);
  if (lib == NULL) {
    lib = dlopen("libharfbuzz.0.dylib", RTLD_NOW | RTLD_GLOBAL);
  }
  if (lib == NULL) {
    dt_die("HarfBuzz (libharfbuzz.so.0) not found");
  }
#endif
  bool ok = true;
  ok = ok && (dt_hb_blob_create = (__typeof__(hb_blob_create)*)dlsym(lib, "hb_blob_create"));
  ok = ok && (dt_hb_face_create = (__typeof__(hb_face_create)*)dlsym(lib, "hb_face_create"));
  ok = ok && (dt_hb_face_get_upem = (__typeof__(hb_face_get_upem)*)dlsym(lib, "hb_face_get_upem"));
  ok = ok && (dt_hb_font_create = (__typeof__(hb_font_create)*)dlsym(lib, "hb_font_create"));
  ok = ok && (dt_hb_font_get_nominal_glyph = (__typeof__(hb_font_get_nominal_glyph)*)dlsym(lib, "hb_font_get_nominal_glyph"));
  ok = ok && (dt_hb_font_get_h_extents = (__typeof__(hb_font_get_h_extents)*)dlsym(lib, "hb_font_get_h_extents"));
  // Named hb_font_get_glyph_shape before HarfBuzz 7.
  dt_hb_font_draw_glyph = (__typeof__(hb_font_draw_glyph)*)dlsym(lib, "hb_font_draw_glyph");
  if (dt_hb_font_draw_glyph == NULL) {
    dt_hb_font_draw_glyph = (__typeof__(hb_font_draw_glyph)*)dlsym(lib, "hb_font_get_glyph_shape");
  }
  ok = ok && dt_hb_font_draw_glyph != NULL;
  ok = ok && (dt_hb_buffer_create = (__typeof__(hb_buffer_create)*)dlsym(lib, "hb_buffer_create"));
  ok = ok && (dt_hb_buffer_clear_contents = (__typeof__(hb_buffer_clear_contents)*)dlsym(lib, "hb_buffer_clear_contents"));
  ok = ok && (dt_hb_buffer_add_utf8 = (__typeof__(hb_buffer_add_utf8)*)dlsym(lib, "hb_buffer_add_utf8"));
  ok = ok && (dt_hb_buffer_guess_segment_properties = (__typeof__(hb_buffer_guess_segment_properties)*)dlsym(lib, "hb_buffer_guess_segment_properties"));
  ok = ok && (dt_hb_buffer_get_glyph_infos = (__typeof__(hb_buffer_get_glyph_infos)*)dlsym(lib, "hb_buffer_get_glyph_infos"));
  ok = ok && (dt_hb_buffer_get_glyph_positions = (__typeof__(hb_buffer_get_glyph_positions)*)dlsym(lib, "hb_buffer_get_glyph_positions"));
  ok = ok && (dt_hb_shape = (__typeof__(hb_shape)*)dlsym(lib, "hb_shape"));
  ok = ok && (dt_hb_draw_funcs_create = (__typeof__(hb_draw_funcs_create)*)dlsym(lib, "hb_draw_funcs_create"));
  ok = ok && (dt_hb_draw_funcs_set_move_to_func = (__typeof__(hb_draw_funcs_set_move_to_func)*)dlsym(lib, "hb_draw_funcs_set_move_to_func"));
  ok = ok && (dt_hb_draw_funcs_set_line_to_func = (__typeof__(hb_draw_funcs_set_line_to_func)*)dlsym(lib, "hb_draw_funcs_set_line_to_func"));
  ok = ok && (dt_hb_draw_funcs_set_quadratic_to_func = (__typeof__(hb_draw_funcs_set_quadratic_to_func)*)dlsym(lib, "hb_draw_funcs_set_quadratic_to_func"));
  ok = ok && (dt_hb_draw_funcs_set_cubic_to_func = (__typeof__(hb_draw_funcs_set_cubic_to_func)*)dlsym(lib, "hb_draw_funcs_set_cubic_to_func"));
  ok = ok && (dt_hb_draw_funcs_set_close_path_func = (__typeof__(hb_draw_funcs_set_close_path_func)*)dlsym(lib, "hb_draw_funcs_set_close_path_func"));
  if (!ok) {
    dt_die("this HarfBuzz is too old: 4.0 or later is needed");
  }
  const char* data[3] = { deui_font_sans, deui_font_mono, deui_font_strong };
  size_t size[3] = { (size_t)(deui_font_sans_end - deui_font_sans), (size_t)(deui_font_mono_end - deui_font_mono), (size_t)(deui_font_strong_end - deui_font_strong) };
  for (int i = 0; i < 3; i += 1) {
    hb_blob_t* blob = dt_hb_blob_create(data[i], (unsigned int)size[i], HB_MEMORY_MODE_READONLY, NULL, NULL);
    hb_face_t* face = dt_hb_face_create(blob, 0);
    dt.font[i] = dt_hb_font_create(face);
    dt.upem[i] = (float)dt_hb_face_get_upem(face);
    if (dt.upem[i] < 16) {
      dt_die("a font that's part of the program couldn't be read");
    }
  }
  dt.buffer = dt_hb_buffer_create();
  dt.draw = dt_hb_draw_funcs_create();
  dt_hb_draw_funcs_set_move_to_func(dt.draw, dt_move, NULL, NULL);
  dt_hb_draw_funcs_set_line_to_func(dt.draw, dt_line, NULL, NULL);
  dt_hb_draw_funcs_set_quadratic_to_func(dt.draw, dt_quad, NULL, NULL);
  dt_hb_draw_funcs_set_cubic_to_func(dt.draw, dt_cubic, NULL, NULL);
  dt_hb_draw_funcs_set_close_path_func(dt.draw, dt_close, NULL, NULL);
  dt.ready = true;
}

// Shaping
// -------

// The code point at `s`, and how many bytes it takes; a byte that isn't
// UTF-8 is taken as itself.
static uint32_t dt_code(const unsigned char* s, size_t left, size_t* took) {
  uint32_t c = s[0];
  size_t n = c < 0x80 ? 1 : (c >> 5) == 6 ? 2 : (c >> 4) == 14 ? 3 : (c >> 3) == 30 ? 4 : 1;
  if (n > left) {
    n = 1;
  }
  if (n == 2) {
    c = ((c & 0x1F) << 6) | (s[1] & 0x3F);
  } else if (n == 3) {
    c = ((c & 0x0F) << 12) | ((uint32_t)(s[1] & 0x3F) << 6) | (s[2] & 0x3F);
  } else if (n == 4) {
    c = ((c & 0x07) << 18) | ((uint32_t)(s[1] & 0x3F) << 12) | ((uint32_t)(s[2] & 0x3F) << 6) | (s[3] & 0x3F);
  }
  *took = n;
  return c;
}

// The requested face if it contains the character. Keep the original
// regular/mono fallback order; strong falls back to regular then mono.
static int dt_font_for(int font, uint32_t code) {
  hb_codepoint_t glyph;
  if (dt_hb_font_get_nominal_glyph(dt.font[font], code, &glyph)) {
    return font;
  }
  int fallback = font == 1 ? 0 : 1;
  if (font == 2 && dt_hb_font_get_nominal_glyph(dt.font[0], code, &glyph)) {
    return 0;
  }
  if (dt_hb_font_get_nominal_glyph(dt.font[fallback], code, &glyph)) {
    return fallback;
  }
  return font;
}

// Where glyphs' outlines are put, if they're wanted.
typedef struct {
  DeuiOutline* out;
  float        x, y;   // the glyph's origin, in pixels
  float        scale;  // pixels to a font unit
} DtPen;

// Shapes text set in a font at a size, run by run of characters in the same
// font, and gives its width in pixels. With `out`, adds each glyph's
// outline to it, the text's left end at x and its baseline at y. With
// `carets`, which has a place for each byte of the text and one more, says
// how far along the text each character starts, and at the last, where the
// text ends: a caret before that character stands there.
static float dt_shape(int font, float size, const char* utf8, float x, float y, DeuiOutline* out, float* carets) {
  size_t len = strlen(utf8);
  const unsigned char* s = (const unsigned char*)utf8;
  float pen = 0;
  size_t at = 0;
  while (at < len) {
    // The run from here of characters in one font.
    size_t took;
    int run = dt_font_for(font, dt_code(s + at, len - at, &took));
    size_t stop = at + took;
    while (stop < len) {
      uint32_t c = dt_code(s + stop, len - stop, &took);
      if (dt_font_for(font, c) != run) {
        break;
      }
      stop += took;
    }
    float scale = size / dt.upem[run];
    dt_hb_buffer_clear_contents(dt.buffer);
    dt_hb_buffer_add_utf8(dt.buffer, utf8, (int)len, (unsigned int)at, (int)(stop - at));
    dt_hb_buffer_guess_segment_properties(dt.buffer);
    dt_hb_shape(dt.font[run], dt.buffer, NULL, 0);
    unsigned int count = 0;
    hb_glyph_info_t* infos = dt_hb_buffer_get_glyph_infos(dt.buffer, &count);
    hb_glyph_position_t* places = dt_hb_buffer_get_glyph_positions(dt.buffer, &count);
    float from = pen;
    for (unsigned int i = 0; i < count; i += 1) {
      if (out != NULL) {
        DtPen p = { out, x + pen + (float)places[i].x_offset * scale, y - (float)places[i].y_offset * scale, scale };
        dt_hb_font_draw_glyph(dt.font[run], infos[i].codepoint, dt.draw, &p);
      }
      pen += (float)places[i].x_advance * scale;
    }
    if (carets != NULL) {
      // HarfBuzz says which of the text each glyph is for, as where that
      // starts (its cluster): several characters can be one glyph (fi), and
      // one character several. Glyphs for the same stretch share its
      // advance, and the characters of a stretch share it evenly. Text set
      // right to left has its glyphs the other way about, and isn't handled:
      // its characters share the run evenly.
      bool forward = true;
      for (unsigned int i = 1; i < count; i += 1) {
        forward = forward && infos[i - 1].cluster <= infos[i].cluster;
      }
      if (!forward || count == 0) {
        size_t chars = 0, k = 0;
        for (size_t b = at; b < stop; b += took) {
          dt_code(s + b, stop - b, &took);
          chars += 1;
        }
        for (size_t b = at; b < stop; b += took) {
          dt_code(s + b, stop - b, &took);
          carets[b] = from + (pen - from) * (float)k / (float)chars;
          k += 1;
        }
      } else {
        float left = from;
        unsigned int i = 0;
        while (i < count) {
          unsigned int j = i;
          float advance = 0;
          while (j < count && infos[j].cluster == infos[i].cluster) {
            advance += (float)places[j].x_advance * scale;
            j += 1;
          }
          size_t first = i == 0 ? at : infos[i].cluster;
          size_t last = j < count ? infos[j].cluster : stop;
          size_t chars = 0, k = 0;
          for (size_t b = first; b < last; b += took) {
            dt_code(s + b, last - b, &took);
            chars += 1;
          }
          for (size_t b = first; b < last; b += took) {
            dt_code(s + b, last - b, &took);
            carets[b] = left + advance * (float)k / (float)chars;
            k += 1;
          }
          left += advance;
          i = j;
        }
      }
      carets[stop] = pen;
    }
    at = stop;
  }
  return pen;
}

// Outlines
// --------

static void dt_cmd(DeuiOutline* o, uint8_t cmd) {
  if (o->ncmds == o->capcmds) {
    o->capcmds = o->capcmds == 0 ? 64 : o->capcmds * 2;
    o->cmds = dt_mem(realloc(o->cmds, o->capcmds));
  }
  o->cmds[o->ncmds] = cmd;
  o->ncmds += 1;
}

// A point of an outline, from font units up the page to pixels down it.
static void dt_pt(DtPen* p, float fx, float fy) {
  DeuiOutline* o = p->out;
  if (o->npts == o->cappts) {
    o->cappts = o->cappts == 0 ? 128 : o->cappts * 2;
    o->pts = dt_mem(realloc(o->pts, (size_t)o->cappts * 2 * sizeof(float)));
  }
  o->pts[2 * o->npts] = p->x + fx * p->scale;
  o->pts[2 * o->npts + 1] = p->y - fy * p->scale;
  o->npts += 1;
}

static void dt_move(hb_draw_funcs_t* f, void* pen, hb_draw_state_t* st, float x, float y, void* u) {
  (void)f; (void)st; (void)u;
  dt_cmd(((DtPen*)pen)->out, DEUI_MOVE);
  dt_pt(pen, x, y);
}

static void dt_line(hb_draw_funcs_t* f, void* pen, hb_draw_state_t* st, float x, float y, void* u) {
  (void)f; (void)st; (void)u;
  dt_cmd(((DtPen*)pen)->out, DEUI_LINE);
  dt_pt(pen, x, y);
}

// A curve with one control point, as the same curve with two.
static void dt_quad(hb_draw_funcs_t* f, void* pen, hb_draw_state_t* st, float cx, float cy, float x, float y, void* u) {
  (void)f; (void)u;
  dt_cmd(((DtPen*)pen)->out, DEUI_CUBIC);
  dt_pt(pen, st->current_x + (cx - st->current_x) * 2 / 3, st->current_y + (cy - st->current_y) * 2 / 3);
  dt_pt(pen, x + (cx - x) * 2 / 3, y + (cy - y) * 2 / 3);
  dt_pt(pen, x, y);
}

static void dt_cubic(hb_draw_funcs_t* f, void* pen, hb_draw_state_t* st, float ax, float ay, float bx, float by,
                     float x, float y, void* u) {
  (void)f; (void)st; (void)u;
  dt_cmd(((DtPen*)pen)->out, DEUI_CUBIC);
  dt_pt(pen, ax, ay);
  dt_pt(pen, bx, by);
  dt_pt(pen, x, y);
}

static void dt_close(hb_draw_funcs_t* f, void* pen, hb_draw_state_t* st, void* u) {
  (void)f; (void)st; (void)u;
  dt_cmd(((DtPen*)pen)->out, DEUI_CLOSE);
}

void deui_text_outline(uint8_t font, float size, const char* utf8, float x, float y, DeuiOutline* out) {
  pthread_mutex_lock(&dt.lock);
  dt_ready();
  dt_shape(font < 3 ? font : 0, size, utf8, x, y, out, NULL);
  pthread_mutex_unlock(&dt.lock);
}

float deui_text_ascent(uint8_t font, float size) {
  pthread_mutex_lock(&dt.lock);
  dt_ready();
  int i = font < 3 ? font : 0;
  hb_font_extents_t e;
  float ascent = size;
  if (dt_hb_font_get_h_extents(dt.font[i], &e)) {
    ascent = (float)e.ascender * size / dt.upem[i];
  }
  pthread_mutex_unlock(&dt.lock);
  return ascent;
}

void deui_outline_free(DeuiOutline* out) {
  free(out->cmds);
  free(out->pts);
  memset(out, 0, sizeof *out);
}

// Widths
// ------

// The width of text set in a font (0: the proportional one, 1: the
// monospace one, 2: the semibold one) at `size` pixels, to the nearest pixel. A function of what
// it's given: the fonts are part of the program. Nothing's remembered here:
// what asks keeps what it's told (`Progred/Layout.lean`'s spans do).
// How tall a font's text is at a size: its ascent and its descent, to the
// pixel above. What text is drawn within, from its top.
uint32_t deui_text_height(uint8_t font, uint32_t size) {
  pthread_mutex_lock(&dt.lock);
  dt_ready();
  int i = font < 3 ? font : 0;
  hb_font_extents_t e;
  float height = (float)size * 1.25f;
  if (dt_hb_font_get_h_extents(dt.font[i], &e)) {
    height = (float)(e.ascender - e.descender) * (float)size / dt.upem[i];
  }
  pthread_mutex_unlock(&dt.lock);
  uint32_t whole = (uint32_t)height;
  return (float)whole < height ? whole + 1 : whole;
}

// How far a font's baseline is under the top of its line at a size, to the
// pixel above: never more than the line is tall.
uint32_t deui_text_rise(uint8_t font, uint32_t size) {
  float ascent = deui_text_ascent(font, (float)size);
  uint32_t whole = ascent <= 0 ? 0 : (uint32_t)ascent;
  uint32_t rise = (float)whole < ascent ? whole + 1 : whole;
  uint32_t height = deui_text_height(font, size);
  return rise < height ? rise : height;
}

uint32_t deui_text_width(uint8_t font, uint32_t size, b_lean_obj_arg text) {
  if (lean_string_size(text) <= 1) {
    return 0;
  }
  pthread_mutex_lock(&dt.lock);
  dt_ready();
  float w = dt_shape(font < 3 ? font : 0, (float)size, lean_string_cstr(text), 0, 0, NULL, NULL);
  pthread_mutex_unlock(&dt.lock);
  return w <= 0 ? 0 : (uint32_t)(w + 0.5f);
}

// The x of a caret before each character of a text, and after the last, in
// pixels: an array of one more than the text has characters.
lean_obj_res deui_text_carets(uint8_t font, uint32_t size, b_lean_obj_arg text) {
  const char* utf8 = lean_string_cstr(text);
  size_t len = lean_string_size(text) - 1;
  float* carets = dt_mem(calloc(len + 1, sizeof(float)));
  pthread_mutex_lock(&dt.lock);
  dt_ready();
  dt_shape(font < 3 ? font : 0, (float)size, utf8, 0, 0, NULL, carets);
  pthread_mutex_unlock(&dt.lock);
  lean_object* out = lean_mk_empty_array();
  size_t took;
  for (size_t b = 0; b < len; b += took) {
    dt_code((const unsigned char*)utf8 + b, len - b, &took);
    out = lean_array_push(out, lean_box((size_t)(carets[b] <= 0 ? 0 : carets[b] + 0.5f)));
  }
  out = lean_array_push(out, lean_box((size_t)(carets[len] <= 0 ? 0 : carets[len] + 0.5f)));
  free(carets);
  return out;
}

// Breaks
// ------

// ICU's names carry its version (ubrk_open_74), which its headers add: so
// the names looked up are the headers', and the library opened is theirs.
#define DT_STR_(x) #x
#define DT_STR(x) DT_STR_(x)

static __typeof__(utext_openUTF8)* dt_utext_openUTF8;
static __typeof__(utext_close)* dt_utext_close;
static __typeof__(ubrk_open)* dt_ubrk_open;
static __typeof__(ubrk_setUText)* dt_ubrk_setUText;
static __typeof__(ubrk_next)* dt_ubrk_next;
static __typeof__(ubrk_getRuleStatus)* dt_ubrk_getRuleStatus;
static __typeof__(ubrk_close)* dt_ubrk_close;
static bool dt_icu;

static void dt_icu_ready(void) {
  if (dt_icu) {
    return;
  }
#ifdef __APPLE__
  void* lib = dlopen("libicuuc." DT_STR(U_ICU_VERSION_MAJOR_NUM) ".dylib", RTLD_NOW | RTLD_GLOBAL);
#else
  void* lib = dlopen("libicuuc.so." DT_STR(U_ICU_VERSION_MAJOR_NUM), RTLD_NOW | RTLD_GLOBAL);
#endif
  if (lib == NULL) {
#ifdef __APPLE__
    dt_die("ICU (libicuuc." DT_STR(U_ICU_VERSION_MAJOR_NUM) ".dylib) not found");
#else
    dt_die("ICU (libicuuc.so." DT_STR(U_ICU_VERSION_MAJOR_NUM) ") not found");
#endif
  }
  bool ok = true;
  ok = ok && (dt_utext_openUTF8 = (__typeof__(utext_openUTF8)*)dlsym(lib, DT_STR(utext_openUTF8)));
  ok = ok && (dt_utext_close = (__typeof__(utext_close)*)dlsym(lib, DT_STR(utext_close)));
  ok = ok && (dt_ubrk_open = (__typeof__(ubrk_open)*)dlsym(lib, DT_STR(ubrk_open)));
  ok = ok && (dt_ubrk_setUText = (__typeof__(ubrk_setUText)*)dlsym(lib, DT_STR(ubrk_setUText)));
  ok = ok && (dt_ubrk_next = (__typeof__(ubrk_next)*)dlsym(lib, DT_STR(ubrk_next)));
  ok = ok && (dt_ubrk_getRuleStatus = (__typeof__(ubrk_getRuleStatus)*)dlsym(lib, DT_STR(ubrk_getRuleStatus)));
  ok = ok && (dt_ubrk_close = (__typeof__(ubrk_close)*)dlsym(lib, DT_STR(ubrk_close)));
  if (!ok) {
    dt_die("ICU's break iterators aren't in the library found");
  }
  dt_icu = true;
}

// Where a text breaks, counted in characters from its start. Of kind 0,
// between what a reader takes as one character (a letter with its accents,
// an emoji made of several): every place a caret can stand, the start and
// the end among them, in order. Of kind 1, its words: each word's start,
// then its end, in order, with what's between words (spaces, punctuation)
// left out. Kind 2 gives possible line breaks. On failure allow caret
// stops between characters but infer no words or line breaks.
lean_obj_res deui_text_breaks(uint8_t kind, b_lean_obj_arg text) {
  const char* utf8 = lean_string_cstr(text);
  size_t len = lean_string_size(text) - 1;
  lean_object* out = lean_mk_empty_array();
  pthread_mutex_lock(&dt.lock);
  dt_icu_ready();
  UErrorCode err = U_ZERO_ERROR;
  UText* ut = dt_utext_openUTF8(NULL, utf8, (int64_t)len, &err);
  UBreakIteratorType type = kind == 2 ? UBRK_LINE : kind == 1 ? UBRK_WORD : UBRK_CHARACTER;
  UBreakIterator* it = U_FAILURE(err) ? NULL : dt_ubrk_open(type, "", NULL, 0, &err);
  if (it != NULL && !U_FAILURE(err)) {
    dt_ubrk_setUText(it, ut, &err);
  }
  if (it == NULL || U_FAILURE(err)) {
    if (kind == 0) {
      size_t took, chars = 0;
      for (size_t b = 0; b < len; b += took) {
        dt_code((const unsigned char*)utf8 + b, len - b, &took);
        out = lean_array_push(out, lean_box(chars));
        chars += 1;
      }
      out = lean_array_push(out, lean_box(chars));
    }
  } else {
    // ICU counts in bytes; the characters before each break are counted as
    // the breaks go by.
    size_t byte = 0, chars = 0, took;
    if (kind != 1) {
      out = lean_array_push(out, lean_box(0));
    }
    for (int32_t next = dt_ubrk_next(it); next != UBRK_DONE; next = dt_ubrk_next(it)) {
      size_t start = chars;
      while (byte < (size_t)next && byte < len) {
        dt_code((const unsigned char*)utf8 + byte, len - byte, &took);
        byte += took;
        chars += 1;
      }
      if (kind != 1) {
        out = lean_array_push(out, lean_box(chars));
      } else if (dt_ubrk_getRuleStatus(it) >= UBRK_WORD_NONE_LIMIT) {
        out = lean_array_push(out, lean_box(start));
        out = lean_array_push(out, lean_box(chars));
      }
    }
  }
  if (it != NULL) {
    dt_ubrk_close(it);
  }
  if (ut != NULL) {
    dt_utext_close(ut);
  }
  pthread_mutex_unlock(&dt.lock);
  return out;
}
