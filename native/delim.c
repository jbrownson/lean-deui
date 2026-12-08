// deui's delimiters, native
// =========================
//
// Parens, brackets and braces drawn as tall as what they're around, as a
// math font's are: the Rust version's (ui/puri/src/delim.rs there), which
// this follows curve for curve. A paren is a crescent whose edges are
// Metafont curves, thicker at the waist as it grows; a bracket is a stem
// with two arms; a brace is two bands that hook at the tips and meet in a
// point. Their curves are worked out here, in floats, as a letter's are in
// its font; Lean says where one goes and how tall, in whole pixels.

#include <math.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include "delim.h"

#define DD_PI 3.14159265358979323846
#define DD_MAX_CONTRAST 1.6
#define DD_TIP 0.4
#define DD_END (45.0 * DD_PI / 180.0)
#define DD_HOOK 0.32
#define DD_POINT 0.38
#define DD_ASC 0.704
#define DD_DESC 0.171
#define DD_TOP_TRIM (0.929 - DD_ASC)
#define DD_BOTTOM_TRIM (0.249 - DD_DESC)
#define DD_BEARING 0.05

typedef struct { double x, y; } DdPt;

// One closed outline being drawn: where it starts, and its pieces, a line
// or a curve each, by its two bends and its end.
typedef struct { bool curve; DdPt a, b, to; } DdSeg;
typedef struct {
  DdPt   start;
  DdSeg* segs;
  int    n, cap;
} DdPath;

static void dd_seg(DdPath* p, DdSeg s) {
  if (p->n == p->cap) {
    p->cap = p->cap ? p->cap * 2 : 32;
    p->segs = realloc(p->segs, (size_t)p->cap * sizeof(DdSeg));
    if (p->segs == NULL) {
      abort();
    }
  }
  p->segs[p->n++] = s;
}


static void dd_line(DdPath* p, double x, double y) {
  DdSeg s = { false, { 0, 0 }, { 0, 0 }, { x, y } };
  dd_seg(p, s);
}

static void dd_curve(DdPath* p, DdPt a, DdPt b, DdPt to) {
  DdSeg s = { true, a, b, to };
  dd_seg(p, s);
}

// The outline drawn the other way round.
static void dd_reverse(DdPath* p) {
  if (p->n == 0) {
    return;
  }
  DdSeg* back = malloc((size_t)p->n * sizeof(DdSeg));
  if (back == NULL) {
    abort();
  }
  DdPt end = p->segs[p->n - 1].to;
  for (int i = p->n - 1, j = 0; i >= 0; i -= 1, j += 1) {
    DdPt from = i > 0 ? p->segs[i - 1].to : p->start;
    back[j].curve = p->segs[i].curve;
    back[j].a = p->segs[i].b;
    back[j].b = p->segs[i].a;
    back[j].to = from;
  }
  memcpy(p->segs, back, (size_t)p->n * sizeof(DdSeg));
  free(back);
  p->start = end;
}

static void dd_out_cmd(DeuiOutline* o, uint8_t cmd) {
  if (o->ncmds == o->capcmds) {
    o->capcmds = o->capcmds ? o->capcmds * 2 : 64;
    o->cmds = realloc(o->cmds, o->capcmds);
    if (o->cmds == NULL) {
      abort();
    }
  }
  o->cmds[o->ncmds++] = cmd;
}

static void dd_out_pt(DeuiOutline* o, DdPt p, bool mirror, double bow, double dx, double dy) {
  if (o->npts == o->cappts) {
    o->cappts = o->cappts ? o->cappts * 2 : 128;
    o->pts = realloc(o->pts, (size_t)o->cappts * 2 * sizeof(float));
    if (o->pts == NULL) {
      abort();
    }
  }
  o->pts[2 * o->npts] = (float)((mirror ? bow - p.x : p.x) + dx);
  o->pts[2 * o->npts + 1] = (float)(p.y + dy);
  o->npts += 1;
}

// Adds a closed outline to what's drawn, mirrored within the bow for a
// closing delimiter, and moved to its place.
static void dd_emit(DeuiOutline* o, DdPath* p, bool mirror, double bow, double dx, double dy) {
  dd_out_cmd(o, DEUI_MOVE);
  dd_out_pt(o, p->start, mirror, bow, dx, dy);
  for (int i = 0; i < p->n; i += 1) {
    if (p->segs[i].curve) {
      dd_out_cmd(o, DEUI_CUBIC);
      dd_out_pt(o, p->segs[i].a, mirror, bow, dx, dy);
      dd_out_pt(o, p->segs[i].b, mirror, bow, dx, dy);
    } else {
      dd_out_cmd(o, DEUI_LINE);
    }
    dd_out_pt(o, p->segs[i].to, mirror, bow, dx, dy);
  }
  dd_out_cmd(o, DEUI_CLOSE);
  free(p->segs);
  p->segs = NULL;
  p->n = p->cap = 0;
}

static double dd_clamp(double v, double lo, double hi) {
  return v < lo ? lo : v > hi ? hi : v;
}

// The control points Metafont gives from{leave}...{arrive}to: John Hobby's
// curve at tension one, kept within the triangle its tangents make so that
// it never inflects.
static void dd_hobby(DdPt from, DdPt leave, DdPt to, DdPt arrive, DdPt* c1, DdPt* c2) {
  DdPt chord = { to.x - from.x, to.y - from.y };
  double ca = atan2(chord.y, chord.x);
  double theta = fmod(fmod(atan2(leave.y, leave.x) - ca + DD_PI, 2 * DD_PI) + 2 * DD_PI, 2 * DD_PI) - DD_PI;
  double phi = fmod(fmod(ca - atan2(arrive.y, arrive.x) + DD_PI, 2 * DD_PI) + 2 * DD_PI, 2 * DD_PI) - DD_PI;
  double st = sin(theta), ct = cos(theta), sf = sin(phi), cf = cos(phi);
  double root5 = sqrt(5.0);
  double num1 = 2.0 + sqrt(2.0) * (st - sf / 16.0) * (sf - st / 16.0) * (ct - cf);
  double den1 = 3.0 * (1.0 + 0.5 * (root5 - 1.0) * ct + 0.5 * (3.0 - root5) * cf);
  double num2 = 2.0 + sqrt(2.0) * (sf - st / 16.0) * (st - sf / 16.0) * (cf - ct);
  double den2 = 3.0 * (1.0 + 0.5 * (root5 - 1.0) * cf + 0.5 * (3.0 - root5) * ct);
  double leaving = fmin(num1 / den1, 4.0);
  double arriving = fmin(num2 / den2, 4.0);
  double sine = fabs(st) * cf + fabs(sf) * ct;
  if (st * sf >= 0.0 && sine > 0.0) {
    leaving = fmin(leaving, fabs(sf) / sine);
    arriving = fmin(arriving, fabs(st) / sine);
  }
  c1->x = from.x + (chord.x * ct - chord.y * st) * leaving;
  c1->y = from.y + (chord.x * st + chord.y * ct) * leaving;
  c2->x = to.x - (chord.x * cf + chord.y * sf) * arriving;
  c2->y = to.y - (-chord.x * sf + chord.y * cf) * arriving;
}

// One crescent as Knuth draws it: each edge a Metafont curve from one end
// through the waist to the other, and the ends cut flat. A tall paren
// stretches each end's run, so that its outer edge leaves no steeper than
// DD_END; the band is `belly` wide at the waist and thins to `tip` wide at
// the ends.
static void dd_paren(DeuiOutline* o, double bow, double top, double bottom, double belly, double tip, bool mirror,
                     double dx, double dy) {
  double mid = (top + bottom) / 2.0, half = (bottom - top) / 2.0;
  double run = fmax(bow - tip, 1e-12);
  double stretch = fmax(half / (run * tan(DD_END)), 3.0);
  DdPt down = { 0.0, 1.0 };
  DdPt outer = { bow - tip, top }, outer_waist = { 0.0, mid };
  DdPt inner = { bow, top }, inner_waist = { belly, mid };
  DdPt o1, o2, i1, i2;
  DdPt outer_leave = { -stretch * (bow - tip), half }, inner_leave = { stretch * (belly - bow), half };
  dd_hobby(outer, outer_leave, outer_waist, down, &o1, &o2);
  dd_hobby(inner, inner_leave, inner_waist, down, &i1, &i2);
#define DD_FLIP(p) ((DdPt){ (p).x, 2.0 * mid - (p).y })
  DdPath path = { outer, NULL, 0, 0 };
  dd_curve(&path, o1, o2, outer_waist);
  dd_curve(&path, DD_FLIP(o2), DD_FLIP(o1), DD_FLIP(outer));
  dd_line(&path, inner.x, 2.0 * mid - inner.y);
  dd_curve(&path, DD_FLIP(i1), DD_FLIP(i2), inner_waist);
  dd_curve(&path, i2, i1, inner);
#undef DD_FLIP
  dd_emit(o, &path, mirror, bow, dx, dy);
}

static void dd_rect(DeuiOutline* o, double x0, double y0, double x1, double y1, bool mirror, double bow, double dx,
                    double dy) {
  DdPath path = { { x0, y0 }, NULL, 0, 0 };
  dd_line(&path, x1, y0);
  dd_line(&path, x1, y1);
  dd_line(&path, x0, y1);
  dd_emit(o, &path, mirror, bow, dx, dy);
}

// A square bracket is monoline: its arms track the weight of its stem,
// both lightened, since square corners read heavier than curves.
static void dd_bracket(DeuiOutline* o, double bow, double top, double bottom, double belly, bool mirror, double dx,
                       double dy) {
  double weight = belly * 0.8;
  dd_rect(o, 0.0, top, fmin(weight, bow), bottom, mirror, bow, dx, dy);
  dd_rect(o, 0.0, top, bow, top + weight, mirror, bow, dx, dy);
  dd_rect(o, 0.0, bottom - weight, bow, bottom, mirror, bow, dx, dy);
}

// An arc of the ellipse at (cx, cy) with radii (rx, ry), from the angle
// `start` through `sweep`, from where the outline is: a curve for each
// eighth of a turn.
static void dd_arc(DdPath* p, double cx, double cy, double rx, double ry, double start, double sweep) {
  int n = (int)ceil(fabs(sweep) / (DD_PI / 4.0));
  n = n < 1 ? 1 : n;
  double step = sweep / n, k = 4.0 / 3.0 * tan(step / 4.0);
  for (int i = 0; i < n; i += 1) {
    double a0 = start + step * i, a1 = a0 + step;
    DdPt p0 = { cx + rx * cos(a0), cy + ry * sin(a0) }, p3 = { cx + rx * cos(a1), cy + ry * sin(a1) };
    DdPt c1 = { p0.x - k * rx * sin(a0), p0.y + k * ry * cos(a0) };
    DdPt c2 = { p3.x + k * rx * sin(a1), p3.y - k * ry * cos(a1) };
    dd_curve(p, c1, c2, p3);
  }
}

// The inner edge of a band whose outer edge is the ellipse at (cx, cy)
// with radii (rx, ry), from `start` through `sweep`: drawn in by `thick`
// where the ellipse runs up and down and by `thin` where it runs across,
// so the band thins toward its ends.
static void dd_tapered(DdPath* p, double cx, double cy, double rx, double ry, double thick, double thin,
                       double start, double sweep) {
  double reach_x = fmax(rx - thin, 0.0), reach_y = fmax(ry - thin, 0.0), taper = thick - thin;
  int n = (int)fmax(ceil(fabs(sweep) / (DD_PI / 2.0) * 4.0), 1.0);
  double step = sweep / n;
  for (int i = 0; i < n; i += 1) {
    double a0 = start + step * i, a1 = start + step * (i + 1);
    double s0 = sin(a0), c0 = cos(a0), s1 = sin(a1), c1 = cos(a1);
    DdPt from = { cx + reach_x * c0 - taper * c0 * c0 * c0, cy + reach_y * s0 };
    DdPt from_slope = { -s0 * (reach_x - 3.0 * taper * c0 * c0), reach_y * c0 };
    DdPt to = { cx + reach_x * c1 - taper * c1 * c1 * c1, cy + reach_y * s1 };
    DdPt to_slope = { -s1 * (reach_x - 3.0 * taper * c1 * c1), reach_y * c1 };
    DdPt b1 = { from.x + from_slope.x * (step / 3.0), from.y + from_slope.y * (step / 3.0) };
    DdPt b2 = { to.x - to_slope.x * (step / 3.0), to.y - to_slope.y * (step / 3.0) };
    dd_curve(p, b1, b2, to);
  }
}

// The brace as math fonts draw it: each half a band that runs straight
// down its arm, curls in a tight hook at its tip, thinning as it goes, and
// ends there in a small round cap; toward the middle it thins again as it
// curves into the point, where the halves meet. The lower half is the
// upper one mirrored and drawn the other way round, so both wind the same
// way and fill as one where they overlap.
static void dd_brace(DeuiOutline* o, double bow, double top, double bottom, double belly, double tip, bool mirror,
                     double dx, double dy) {
  double weight = fmin(belly, bow / 2.0), half_weight = weight / 2.0;
  double mid = (top + bottom) / 2.0;
  double end = bow - tip / 2.0, arm = bow / 2.0;
  double reach = fmax(mid - top - half_weight, 0.0);
  double hook = fmax(fmin(dd_clamp(reach / 4.0, DD_HOOK * bow, bow), reach * 0.45), half_weight);
  double point = fmax(fmin(dd_clamp(reach / 4.0, DD_POINT * bow, bow), reach * 0.55), tip);
  double hook_y = top + half_weight + hook;
  double hook_rx = end - arm + half_weight, hook_ry = hook + half_weight;
  for (int pass = 0; pass < 2; pass += 1) {
    double sign = pass == 0 ? 1.0 : -1.0;
#define DD_Y(v) (mid + sign * ((v) - mid))
    double hook_cy = DD_Y(hook_y), point_cy = DD_Y(mid - point);
    DdPath half = { { end, DD_Y(top) }, NULL, 0, 0 };
    dd_arc(&half, end, hook_cy, hook_rx, hook_ry, -sign * DD_PI / 2.0, -sign * DD_PI / 2.0);
    dd_line(&half, arm - half_weight, DD_Y(mid - point));
    dd_arc(&half, 0.0, point_cy, arm - half_weight, point - tip / 2.0, 0.0, sign * DD_PI / 2.0);
    dd_line(&half, 0.0, DD_Y(mid + tip / 2.0));
    dd_arc(&half, 0.0, point_cy, arm + half_weight, point + tip / 2.0, sign * DD_PI / 2.0, -sign * DD_PI / 2.0);
    dd_line(&half, arm + half_weight, DD_Y(hook_y));
    dd_tapered(&half, end, hook_cy, hook_rx, hook_ry, weight, tip, sign * DD_PI, sign * DD_PI / 2.0);
    dd_arc(&half, end, DD_Y(top + tip / 2.0), tip / 2.0, tip / 2.0, sign * DD_PI / 2.0, -sign * DD_PI);
#undef DD_Y
    if (sign < 0.0) {
      dd_reverse(&half);
    }
    dd_emit(o, &half, mirror, bow, dx, dy);
  }
}

void deui_delim_outline(uint8_t delim, uint8_t closing, float size_, float ascent_, float descent_, float x, float y,
                        DeuiOutline* out) {
  double size = size_;
  // The style for a text size: parens and brackets share a bow of three
  // tenths of it, braces take half as much again; `line` is the height of
  // one line, which the contrast is measured against.
  double stem = size * 0.075, bow = size * (delim == 2 ? 0.45 : 0.30), line = size * 1.18;
  double ascent = fmax(ascent_, DD_ASC * size), descent = fmax(descent_, DD_DESC * size);
  double top = -ascent, bottom = descent;
  if (delim != 1) {
    top = -fmax(ascent - DD_TOP_TRIM * size, DD_ASC * size);
    bottom = fmax(descent - DD_BOTTOM_TRIM * size, DD_DESC * size);
  }
  bottom = fmax(bottom, top + stem);
  // The belly thickens with the square root of the height in lines, up to
  // a modest most; the ends thin to a part of it.
  double belly = stem * dd_clamp(sqrt((bottom - top) / line), 1.0, DD_MAX_CONTRAST);
  double tip = belly * DD_TIP;
  double dx = x + DD_BEARING * size, dy = y;
  bool mirror = closing != 0;
  if (delim == 0) {
    dd_paren(out, bow, top, bottom, belly, tip, mirror, dx, dy);
  } else if (delim == 1) {
    dd_bracket(out, bow, top, bottom, belly, mirror, dx, dy);
  } else {
    dd_brace(out, bow, top, bottom, belly, tip, mirror, dx, dy);
  }
}
