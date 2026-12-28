# Native background reply wake

The native event loop formerly waited up to 16 ms to see a completed worker
reply. A background reply now optionally signals the host after its mailbox
publication, or after the original task has actually finished. The signal is
a wake hint, not an answer or an editor event. Ordinary generation-checked
polling still decides what gets accepted. Obsolete completions can wake cleanup
without applying an obsolete answer. The callback is optional, including on
the browser host.

SDL owns the event queue. The native wake gate coalesces at most one queued
background event and synchronizes enqueue with close; a failed push leaves it
eligible for a retry. The existing file-dialog event is distinct. The native
loop retains its 16 ms fallback for pending workers and playback, and the
ordinary indefinite wait while idle.

## Verification

- `lake build native_wake_latency_check` and
  `.lake/build/bin/native_wake_latency_check` run the actual headless editor
  worker/current-generation acceptance with identical real cube camera
  motion, exact draft/final RGBA and graph/history parity. They also run actual
  source request/acceptance/cancellation with controlled loader delays.
  The **test** substitutes a native timed condition-variable wait for SDL,
  avoiding extra sleeping Lean tasks in the worker pool.
- `cc -std=c11 -O2 -Wall -Wextra -Werror -pthread native/wake_gate_check.c -o /tmp/wake_gate_check`
  then `/tmp/wake_gate_check` tests the gate under multiple producer threads,
  coalescing, drain races, failed enqueue and close.
- The private linked-native regression
  `.lake/build/bin/progred --native-wake-check` tests the actual SDL
  headless event API and cross-thread push. It requires the ordinary native
  dependencies but no video device or visible window. Native macOS CI runs it.

In a Linux two-Lean-thread headless paired experiment, twelve real cube
motion previews yielded median wall time 21.388 ms with polling and 17.474 ms
with notification; the median final publication-to-accepted-frame latency
was 8.262 vs 3.781 ms. A separate pair measured 8.562 vs 4.476 ms for that
latency. Controlled source completions improved from 9–15 ms to 30–130 µs
in most trials (one 1.016 ms outlier). A separate whole-test process pair
measured 6.437 vs 6.802 user CPU seconds; this is a latency optimization, not
a demonstrated overall CPU reduction. These are headless host acceptance
measurements, not physical GPU present latency or a hardware display result.
