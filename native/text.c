// deui's text, native (HarfBuzz)
// ==============================
//
// How wide text is, and the outlines to draw it by: the effects under
// Deui/Font.lean, and what the screen draws labels from. HarfBuzz shapes
// the text, which is to say picks the glyphs and places them, and gives
// each glyph's outline. It's opened with dlopen on first use; only its
// header is needed to build.
//
// There are two fonts, Noto Sans and Noto Sans Mono, and they're part of
// the program: their files are assembled into it (see lakefile.lean). So
// the width of a text is a function of the text, and Lean calls it as one.
//
// A character one font lacks is set in the other, if it has it: Noto Sans
// has no arrows, and Noto Sans Mono does.
//
// One thread at a time: a lock is held while HarfBuzz works.

#include <lean/lean.h>
#include <dlfcn.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <harfbuzz/hb.h>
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

extern const char deui_font_sans[], deui_font_sans_end[];
extern const char deui_font_mono[], deui_font_mono_end[];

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
  hb_font_t*       font[2];
  float            upem[2];
  hb_buffer_t*     buffer;
  hb_draw_funcs_t* draw;
} dt = { PTHREAD_MUTEX_INITIALIZER, false, { NULL, NULL }, { 1000, 1000 }, NULL, NULL };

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

// Opens HarfBuzz and the two fonts, once. Without them there's no text to
// lay out, and the program stops: the lock is held.
static void dt_ready(void) {
  if (dt.ready) {
    return;
  }
  void* lib = dlopen("libharfbuzz.so.0", RTLD_NOW | RTLD_GLOBAL);
  if (lib == NULL) {
    lib = dlopen("libharfbuzz.0.dylib", RTLD_NOW | RTLD_GLOBAL);
  }
  if (lib == NULL) {
    dt_die("HarfBuzz (libharfbuzz.so.0) not found");
  }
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
  const char* data[2] = { deui_font_sans, deui_font_mono };
  size_t size[2] = { (size_t)(deui_font_sans_end - deui_font_sans), (size_t)(deui_font_mono_end - deui_font_mono) };
  for (int i = 0; i < 2; i += 1) {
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

// The font a character is set in: the one asked for if it has the
// character, or else the other if that does.
static int dt_font_for(int font, uint32_t code) {
  hb_codepoint_t glyph;
  if (dt_hb_font_get_nominal_glyph(dt.font[font], code, &glyph)) {
    return font;
  }
  if (dt_hb_font_get_nominal_glyph(dt.font[1 - font], code, &glyph)) {
    return 1 - font;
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
// outline to it, the text's left end at x and its baseline at y.
static float dt_shape(int font, float size, const char* utf8, float x, float y, DeuiOutline* out) {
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
    for (unsigned int i = 0; i < count; i += 1) {
      if (out != NULL) {
        DtPen p = { out, x + pen + (float)places[i].x_offset * scale, y - (float)places[i].y_offset * scale, scale };
        dt_hb_font_draw_glyph(dt.font[run], infos[i].codepoint, dt.draw, &p);
      }
      pen += (float)places[i].x_advance * scale;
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
  dt_shape(font == 1 ? 1 : 0, size, utf8, x, y, out);
  pthread_mutex_unlock(&dt.lock);
}

float deui_text_ascent(uint8_t font, float size) {
  pthread_mutex_lock(&dt.lock);
  dt_ready();
  int i = font == 1 ? 1 : 0;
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

// A memo of widths, by font, size and text: a layout asks for the same ones
// over and over, and shaping is most of what a width costs. What's kept is
// found by all of what the width is a function of, and compared whole, so
// one kept can't be wrong, only unused; a width that lands where another is
// takes its place, so there are never more than these. If fonts are ever
// loaded while the program runs, which font it is belongs in what's
// compared.
enum { DT_KEPT = 1 << 15 };

typedef struct {
  char*    text;
  uint32_t len;
  uint32_t size;
  uint32_t width;
  uint8_t  font;
} DtWidth;

static DtWidth dt_widths[DT_KEPT];

// The width of text set in a font (0: the proportional one, 1: the
// monospace one) at `size` pixels, to the nearest pixel. A function of what
// it's given: the fonts are part of the program.
uint32_t deui_text_width(uint8_t font, uint32_t size, b_lean_obj_arg text) {
  const char* s = lean_string_cstr(text);
  uint32_t len = (uint32_t)(lean_string_size(text) - 1);
  if (len == 0) {
    return 0;
  }
  font = font == 1 ? 1 : 0;
  uint64_t h = 1469598103934665603ull ^ font;
  h = (h * 1099511628211ull) ^ size;
  for (uint32_t i = 0; i < len; i += 1) {
    h = (h * 1099511628211ull) ^ (unsigned char)s[i];
  }
  h *= 1099511628211ull;
  DtWidth* kept = &dt_widths[(h ^ (h >> 32)) & (DT_KEPT - 1)];
  pthread_mutex_lock(&dt.lock);
  if (kept->text != NULL && kept->len == len && kept->size == size && kept->font == font &&
      memcmp(kept->text, s, len) == 0) {
    uint32_t width = kept->width;
    pthread_mutex_unlock(&dt.lock);
    return width;
  }
  dt_ready();
  float w = dt_shape(font, (float)size, s, 0, 0, NULL);
  uint32_t width = w <= 0 ? 0 : (uint32_t)(w + 0.5f);
  free(kept->text);
  kept->text = dt_mem(malloc(len));
  memcpy(kept->text, s, len);
  kept->len = len;
  kept->size = size;
  kept->font = font;
  kept->width = width;
  pthread_mutex_unlock(&dt.lock);
  return width;
}
