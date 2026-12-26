/* Standalone bridge candidate; no Lean editor or JS renderer changes. */
#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unicode/udata.h>
#include <unicode/uclean.h>
#include <unicode/ubrk.h>
#include <unicode/utext.h>
#include <unicode/icudataver.h>
#include "text.h"

/* ICU retains the pointer; process/worker owns the allocation for its lifetime. */
static const void *installed_data;
LEAN_EXPORT int deui_web_text_install(const void *data, size_t len) {
  if (installed_data || !data || len < 32 || ((uintptr_t)data & 15)) return 0;
  const uint8_t *b = data;
  if (b[2] != 0xda || b[3] != 0x27) return 0;
  UErrorCode err = U_ZERO_ERROR;
  udata_setFileAccess(UDATA_NO_FILES, &err);
  if (U_FAILURE(err)) return 0;
  err = U_ZERO_ERROR;
  udata_setCommonData(data, &err);
  if (err != U_ZERO_ERROR) return 0;
  installed_data = data;
  u_init(&err);
  if (U_FAILURE(err)) return 0;
  UVersionInfo v;
  u_getDataVersion(v, &err);
  if (U_FAILURE(err) || v[0] != 76 || v[1] != 1) return 0;
  for (int k=0; k<3; ++k) {
    err = U_ZERO_ERROR;
    UBreakIteratorType t = k==0 ? UBRK_CHARACTER : k==1 ? UBRK_WORD : UBRK_LINE;
    UText *ut = utext_openUTF8(NULL, "abc", 3, &err);
    UBreakIterator *it = U_SUCCESS(err) ? ubrk_open(t, "", NULL, 0, &err) : NULL;
    if (it && U_SUCCESS(err)) ubrk_setUText(it, ut, &err);
    int ok = it && ut && U_SUCCESS(err) && ubrk_next(it) != UBRK_DONE;
    if (it) ubrk_close(it);
    if (ut) utext_close(ut);
    if (!ok) return 0;
  }
  return 1;
}

/* malloc'd buffer: uint32 ncmds, uint32 npts (points), command bytes padded
 * to 4 bytes, then 2*npts float32 baseline-local coordinates.
 * Caller copies then frees. No native renderer or document state retained. */
LEAN_EXPORT void *deui_web_outline(uint8_t font, uint32_t size, const char *text) {
  if (!installed_data || !text) return NULL;
  DeuiOutline o = {0};
  deui_text_outline(font, (float)size, text, 0, 0, &o);
  if ((size_t)o.ncmds > SIZE_MAX-11u) { deui_outline_free(&o); return NULL; }
  size_t padded = ((size_t)o.ncmds + 3u) & ~(size_t)3u;
  if ((size_t)o.npts > (SIZE_MAX-8u-padded)/(2*sizeof(float))) {
    deui_outline_free(&o); return NULL;
  }
  size_t pts = (size_t)o.npts*2*sizeof(float);
  uint8_t *buf = malloc(8u+padded+pts);
  if (!buf) { deui_outline_free(&o); return NULL; }
  uint32_t counts[2] = {o.ncmds,o.npts};
  memcpy(buf, counts, 8);
  if (o.ncmds) memcpy(buf+8,o.cmds,o.ncmds);
  if (padded>o.ncmds) memset(buf+8+o.ncmds,0,padded-o.ncmds);
  if (pts) memcpy(buf+8+padded,o.pts,pts);
  deui_outline_free(&o);
  return buf;
}
