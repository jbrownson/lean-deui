// deui's delimiters, native: what the screen asks of it. See delim.c.

#ifndef DEUI_DELIM_H
#define DEUI_DELIM_H

#include <stdint.h>
#include "text.h"

// Adds to `out` the outline of a delimiter (0: a paren, 1: a bracket, 2: a
// brace), opening or closing, drawn for text of `size` pixels, the left end
// of its baseline at (x, y), reaching `ascent` above the baseline and
// `descent` below, or as far as one beside a line of text where those are
// less.
void deui_delim_outline(uint8_t delim, uint8_t closing, float size, float ascent, float descent, float x, float y,
                        DeuiOutline* out);

#endif
