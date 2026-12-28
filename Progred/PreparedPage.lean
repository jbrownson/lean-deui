import Progred.Laid

/-! Cancellable preparation of an *entire* exact page, a worker-side
alternative to synchronous `Kept.of`. Every completed part contributes
its answer and cache once. A partial batch is never a Window or a Kept.
-/
namespace Progred.Boxed.PreparedPage

open Progred Deui

private def prepareLoop {α β : Type} (f : α → β) (sink : IO.Ref (Option β))
    (report : Nat → IO Unit) (remaining : List α) (done : List β) (count : Nat) :
    IO (Option {ys : List β // ys = done.reverse ++ remaining.map f}) := do
  if ← IO.checkCanceled then return none
  match h : remaining with
  | [] => return some ⟨done.reverse, by simp [h]⟩
  | x :: xs =>
    let y := f x
    -- A pure let is not an execution barrier in compiled Lean. Publishing
    -- the computed pair to a private sink forces exactly this part before
    -- the cancellation/next-part check. No partial result reaches a Window.
    sink.set (some y)
    if ← IO.checkCanceled then return none
    report (count+1)
    let some rest ← prepareLoop f sink report xs (y::done) (count+1) | return none
    return some ⟨rest.val, by
      rw [rest.property]
      simp [h,y,List.reverse_cons,List.append_assoc]⟩

def preparePairs {α β : Type} (f : α → β) (xs : List α) (report : Nat → IO Unit) :
    IO (Option {ys : List β // ys = xs.map f}) := do
  let sink ← IO.mkRef (none : Option β)
  let some made ← prepareLoop f sink report xs [] 0 | return none
  return some ⟨made.val, by simpa using made.property⟩

/-- Assemble the same incremental cache as the normal shared initial map
from completed exact pairs: no fresh layout, hash, or estimated extent. -/
def assemble (s : Setting) (m : Model) (context : Context.Value)
    (pairs : List (Piece × pieceU.Cache)) : List Piece × paged.Cache :=
  let ks := (pairs.map Prod.snd).toArray
  (pairs.map Prod.fst, ((s,m),(context,ks,Lists.countBad adjKind (ks.toList.map pieceKind),
    Lists.allBlocks pieceMask ks)))

theorem assemble_exact (s : Setting) (m : Model) (pairs : List (Piece × pieceU.Cache))
    (h : pairs = (Boxed.source.f (s,m)).2.map (fun e => pieceU.f ((Boxed.source.f (s,m)).1,e))) :
    assemble s m (Boxed.source.f (s,m)).1 pairs = paged.f (s,m) := by
  rw [h]
  simp only [assemble,paged,compose,cached,List.map_map,Function.comp_def]
  let a : Context.Value × List Display.Entry := ((s,m.selection,m.seen,m.doc.cells),m.viewEntries)
  change _ = (((Lists.mapUnderAtU pieceU idle quiet pieceKind adjKind pieceMask targets).f a).1,
    ((s,m),((Lists.mapUnderAtU pieceU idle quiet pieceKind adjKind pieceMask targets).f a).2))
  rw [Lists.mapUnderAtU_f]
  simp [a,source,Editor.source,List.map_map,Function.comp_def]
  rfl

/-- Progress is exact completed pieces. Cancellation is checked between
parts, bounded by one existing fully lawful part layout computation.
An accepted answer contains the same complete cache as `Kept.of`. -/
def prepare (s : Setting) (m : Model) (report : Nat → Nat → IO Unit := fun _ _ => pure ()) :
    IO (Option (Kept s m)) := do
  if ← IO.checkCanceled then return none
  let input := Boxed.source.f (s,m)
  let total := input.2.length
  report 0 total
  let some pairs ← preparePairs (fun e => pieceU.f (input.1,e)) input.2 (fun n => report n total) | return none
  if ← IO.checkCanceled then return none
  let made := assemble s m input.1 pairs.val
  return some ⟨made,assemble_exact s m _ pairs.property,(⟨made.1⟩ : Page).height,rfl⟩

/-- Model changes already received from the ordinary projection worker may
be applied to the prepared raw page before presenting it. The whole graph,
library, focus, selection, folds, and preset must be the same; only these
ordinary three reply fields and the model's rest may differ. -/
def projectionEdits (target : Model) : List Model.Edit :=
  [.change (.results target.results),.change (.layouts target.layouts),
    .change (.projectionErrors target.projectionErrors)] ++ [.rest target]

theorem projectionEdits_run (before target : Model)
    (read : before.toRead = {target.toRead with
      results := before.results,layouts := before.layouts,projectionErrors := before.projectionErrors})
    (taken : target.taken = target) :
    run Editor.edits (projectionEdits target) before = target := by
  unfold projectionEdits
  rw [run_append]
  have hread : (run Editor.edits [.change (.results target.results),.change (.layouts target.layouts),
      .change (.projectionErrors target.projectionErrors)] before).toRead = target.toRead := by
    change ({before.toRead with
      results := target.results
      layouts := target.layouts
      projectionErrors := target.projectionErrors} : Progred.Read) = target.toRead
    rw [read]
  show ({target with toRead := _,log := [],base := _,noted := rfl} : Model) = target
  simp only [hread]
  exact taken

/-- The lawful ordinary derivative, not a substitute projection or a
piece-slot approximation, brings the prepared page to the actual model. -/
def retarget {s : Setting} {before target : Model} (k : Kept s before)
    (read : before.toRead = {target.toRead with
      results := before.results,layouts := before.layouts,projectionErrors := before.projectionErrors})
    (taken : target.taken = target) : Kept s target :=
  (projectionEdits_run before target read taken) ▸ k.moved s (projectionEdits target)

end Progred.Boxed.PreparedPage
