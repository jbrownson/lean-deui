#!/usr/bin/env python3
"""Wait for a genuine new field-editor page, not its intermediate hash event."""
import time
from playwright.sync_api import Error as PlaywrightError

MODES=["exact-f64","fidget","lean"]
def wait_controls(page,slug,mode,ci,*,previous=None,require_clean_query=True):
    assert mode in MODES
    fragment="#"+slug+("~"+mode if mode!="exact-f64" else "")
    deadline=time.monotonic()+30;last=None
    while time.monotonic()<deadline:
        try:
            last=page.evaluate("""()=>{
              const d=document.querySelector('#document'),r=document.querySelector('#renderer');
              return {origin:performance.timeOrigin,hash:location.hash,search:location.search,
                document:d?.value??null,renderer:r?.value??null,
                modes:r?Array.from(r.options,x=>x.value):[],
                harness:!!window.editor,status:document.querySelector('#status')?.textContent??null,
                readyState:document.readyState};
            }""")
        except PlaywrightError as e:
            # A real reload can destroy the previous execution context during
            # our sample. Do not suppress unrelated Playwright failures.
            if not any(t in str(e).lower() for t in ("execution context was destroyed","cannot find context","because of a navigation","target navigated")):
                raise
            page.wait_for_timeout(100);continue
        if (previous is None or last["origin"]!=previous) and last["hash"]==fragment and (
            not require_clean_query or not last["search"]) and last["document"]==slug and last["renderer"]==mode and (
            last["modes"]==MODES and last["harness"] is ci and last["readyState"]!="loading"):
            return last
        page.wait_for_timeout(100)
    raise RuntimeError(f"Field controls did not initialize in expected fresh document: slug={slug}, mode={mode}, previous={previous}, observed={last}")

def choose_reload(page,selector,value,slug,mode,ci):
    # history.replaceState may emit a same-document navigation event before
    # location.reload(). A URL/expect_navigation result alone is not evidence.
    previous=page.evaluate("performance.timeOrigin")
    page.locator(selector).select_option(value)
    return wait_controls(page,slug,mode,ci,previous=previous)
