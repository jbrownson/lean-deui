// deui's text, native: what the screen asks of it. See text.c.

#ifndef DEUI_TEXT_H
#define DEUI_TEXT_H

#include <stdint.h>

// The outlines of a run of text, as a path: its commands, and their points,
// two floats each. A close takes no point, a move or a line one, a curve
// three. The numbers are ThorVG's for the same commands.
enum { DEUI_CLOSE = 0, DEUI_MOVE = 1, DEUI_LINE = 2, DEUI_CUBIC = 3 };

typedef struct {
  uint8_t* cmds;
  uint32_t ncmds, capcmds;
  float*   pts;
  uint32_t npts, cappts;  // points, not floats
} DeuiOutline;

// Adds to `out` the outlines of `utf8` set in a font (0: the proportional
// one, 1: the monospace one, 2: the semibold one) at `size` pixels, its left end at x and its
// baseline at y, down the screen.
void deui_text_outline(uint8_t font, float size, const char* utf8, float x, float y, DeuiOutline* out);

// How far a font's baseline is under the top of its line, at `size` pixels.
float deui_text_ascent(uint8_t font, float size);

void deui_outline_free(DeuiOutline* out);

#endif
