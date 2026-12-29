import Progred.GidText.Selective

/-! Optional existing-grammar transport experiment. An omitted position is
not an absent identity: the existing reader restores the exact canonical
spread. Noncanonical lists always retain every written position. -/
namespace Progred.GidText.CompactPositions
open Progred

def canonical (items : List (Position × Syn)) : Bool :=
  decide (items.map Prod.fst = Position.spread items.length)

theorem canonical_exact (items : List (Position × Syn)) :
    canonical items = true → items.map Prod.fst = Position.spread items.length := by
  simp [canonical]

-- The unchanged reader reconstructs exactly this sequence. The universal
-- read_filePieces and load_writeImplicitWithNames laws below verify the
-- complete alternate spelling; explicit conversion also checks the exact graph.

mutual
def synPieces : Syn → List Piece
  | .ref r => [.tok r.tok]
  | .blob b => [.tok (.blob b)]
  | .text s => [.tok (.text s)]
  | .list items =>
    .tok .lbracket :: itemPieces (canonical items) items ++ closing items.isEmpty 0 .rbracket
  | .record fields =>
    .tok .lbrace :: fieldPieces fields ++ closing fields.isEmpty 0 .rbrace

def itemPieces (implicitPositions : Bool) : List (Position × Syn) → List Piece
  | [] => []
  | (p,v)::rest =>
    [.line 0] ++ (if implicitPositions then [] else [.tok (.blob p.val), .tok .colon, .space]) ++
      synPieces v ++ [.tok .comma] ++ itemPieces implicitPositions rest

def fieldPieces : List (Ref × Syn) → List Piece
  | [] => []
  | (r,v)::rest =>
    [.line 0,.tok r.tok,.tok .colon,.space] ++ synPieces v ++ [.tok .comma] ++ fieldPieces rest
end

private def zeroIndent : Piece → Piece
  | .line _ => .line 0
  | p => p

def filePieces (f : File) : List Piece :=
  [.tok .lbrace,.line 0,.tok (.text "binders"),.tok .colon,.space,.tok .lbrace] ++
    (bindersPieces f.binders).map zeroIndent ++
    [.line 0,.tok .rbrace,.tok .comma,.line 0,.tok (.text "cells"),.tok .colon,.space,.tok .lbrace] ++
    fieldPieces f.cells ++ [.line 0,.tok .rbrace,.tok .comma] ++
    (match f.root with
      | none => []
      | some r => [.line 0,.tok (.text "root"),.tok .colon,.space] ++ synPieces r ++ [.tok .comma]) ++
    [.line 0,.tok .rbrace,.line 0]

-- Count exact positions which must remain explicit.
mutual
def noncanonicalPositions : Syn → Nat
  | .list items => (if canonical items then 0 else items.length) + itemCount items
  | .record fields => fieldCount fields
  | _ => 0
def itemCount : List (Position × Syn) → Nat
  | [] => 0
  | (_,v)::rest => noncanonicalPositions v + itemCount rest
def fieldCount : List (Ref × Syn) → Nat
  | [] => 0
  | (_,v)::rest => noncanonicalPositions v + fieldCount rest
end

def retainedPositions (d : Document) : Nat :=
  let f := File.ofIds d
  fieldCount f.cells + (f.root.map noncanonicalPositions).getD 0


/-! The second spelling is an exact inverse of the original reader, including
explicit positions on edited lists. The canonical condition compares actual
positions rather than asserting that a source capture is canonical. -/

private theorem zipProjections (xs : List (Position × Syn)) :
    (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,v⟩ := x
    simp [ih]

theorem positioned_none_of_canonical (xs : List (Position × Syn))
    (h : canonical xs = true) :
    positioned (xs.map fun x => (none,x.2)) = .ok xs := by
  have eq := canonical_exact xs h
  cases xs with
  | nil => rfl
  | cons x xs =>
    have missing : positions? ((x::xs).map fun y => (none,y.2)) = none := by
      simp [positions?]
    have allNone (ys : List (Position × Syn)) :
        ((ys.map fun y => (none,y.2)) : List (Option Position × Syn)).all
          (·.1.isNone) = true := by
      induction ys with
      | nil => rfl
      | cons y ys ih => simp [ih]
    have all := allNone (x::xs)
    rw [positioned, missing, if_pos all]
    simp only [List.length_map, List.map_map, Function.comp_def]
    rw [← eq]
    exact congrArg Except.ok (zipProjections (x::xs))

private theorem positioned_some_projected (xs : List (Position × Syn)) :
    positioned (xs.map fun x => (some x.1,x.2)) = .ok xs := by
  have all : positions? (xs.map fun x => (some x.1,x.2)) = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨p,v⟩ := x
      simp [positions?,ih]
  simp [positioned,all]

mutual
theorem value_compactPieces (v : Syn) (rest : List Tok) :
    Gives (value (toks (synPieces v) ++ rest)) v rest := by
  cases v with
  | ref r => cases r <;> exact ⟨by simp [synPieces, Ref.tok], by simp [synPieces, Ref.tok, value]⟩
  | blob bytes => exact ⟨by simp [synPieces], by simp [synPieces, value]⟩
  | text s => exact ⟨by simp [synPieces], by simp [synPieces, value]⟩
  | list xs =>
    -- Split before constructing the dependent suffix proof, rather than
    -- generalizing a Boolean which already occurs in that proof type.
    cases good : canonical xs with
    | false =>
      have shape : toks (synPieces (.list xs)) ++ rest =
          .lbracket :: (toks (itemPieces false xs) ++ .rbracket :: rest) := by
        simp [synPieces,good]
      obtain ⟨h,inside⟩ := items_compactPieces false xs rest
      rw [shape]
      refine ⟨by simp; omega, ?_⟩
      rw [value,inside]
      simp [positioned_some_projected]
    | true =>
      have shape : toks (synPieces (.list xs)) ++ rest =
          .lbracket :: (toks (itemPieces true xs) ++ .rbracket :: rest) := by
        simp [synPieces,good]
      obtain ⟨h,inside⟩ := items_compactPieces true xs rest
      rw [shape]
      refine ⟨by simp; omega, ?_⟩
      rw [value,inside]
      simp [positioned_none_of_canonical xs good]
  | record fs =>
    have shape : toks (synPieces (.record fs)) ++ rest =
        .lbrace :: (toks (fieldPieces fs) ++ .rbrace :: rest) := by simp [synPieces]
    obtain ⟨h,inside⟩ := fields_compactPieces fs rest
    rw [shape]
    exact ⟨by simp; omega, by rw [value, inside]⟩

theorem items_compactPieces (implicitPositions : Bool)
    (xs : List (Position × Syn)) (rest : List Tok) :
    Gives (GidText.items (toks (itemPieces implicitPositions xs) ++ .rbracket :: rest))
      (xs.map fun x => ((if implicitPositions then none else some x.1),x.2)) rest := by
  cases xs with
  | nil => exact ⟨by simp [itemPieces], by simp [itemPieces,GidText.items]⟩
  | cons x xs =>
    obtain ⟨p,v⟩ := x
    cases implicitPositions
    · have shape : toks (itemPieces false ((p,v)::xs)) ++ .rbracket :: rest =
          .blob p.val :: .colon :: (toks (synPieces v) ++
            .comma :: (toks (itemPieces false xs) ++ .rbracket :: rest)) := by
        simp [itemPieces]
      obtain ⟨_,first⟩ := value_compactPieces v (.comma :: (toks (itemPieces false xs) ++ .rbracket :: rest))
      obtain ⟨_,others⟩ := items_compactPieces false xs rest
      rw [shape]
      exact ⟨by simp; omega, by
        rw [GidText.items, dite_eq_left p.property, first]
        simp only [comma]
        rw [others] <;> rfl⟩
    · have shape : toks (itemPieces true ((p,v)::xs)) ++ .rbracket :: rest =
          toks (synPieces v) ++ .comma :: (toks (itemPieces true xs) ++ .rbracket :: rest) := by
        simp [itemPieces]
      obtain ⟨_,first⟩ := value_compactPieces v (.comma :: (toks (itemPieces true xs) ++ .rbracket :: rest))
      obtain ⟨_,others⟩ := items_compactPieces true xs rest
      rw [shape]
      refine ⟨by simp; omega, ?_⟩
      -- The overlapping parser equations have impossible alternate-pattern
      -- obligations. Prove the selected read and discharge those separately,
      -- just as the ordinary field-reader inverse does.
      cases v with
      | ref r =>
        cases r <;>
          · simp only [synPieces, Ref.tok, toks_tok, toks_nil, List.cons_append,List.nil_append] at first ⊢
            rw [GidText.items]
            · rw [first]
              simp only [List.head?, Option.some.injEq, reduceCtorEq, ↓reduceIte, comma]
              rw [others] <;> rfl
            all_goals nofun
      | blob bytes =>
        simp only [synPieces,toks_tok,toks_nil,List.cons_append,List.nil_append] at first ⊢
        rw [GidText.items]
        · rw [first]
          simp only [List.head?, Option.some.injEq, reduceCtorEq, ↓reduceIte, comma]
          rw [others] <;> rfl
        all_goals nofun
      | text s =>
        simp only [synPieces,toks_tok,toks_nil,List.cons_append,List.nil_append] at first ⊢
        rw [GidText.items]
        · rw [first]
          simp only [List.head?, Option.some.injEq, reduceCtorEq, ↓reduceIte, comma]
          rw [others] <;> rfl
        all_goals nofun
      | list ys =>
        simp only [synPieces,toks_tok,toks_append,toks_closing,List.cons_append,List.nil_append,List.append_assoc] at first ⊢
        rw [GidText.items]
        · rw [first]
          simp only [List.head?, Option.some.injEq, reduceCtorEq, ↓reduceIte, comma]
          rw [others] <;> rfl
        all_goals nofun
      | record fs =>
        simp only [synPieces,toks_tok,toks_append,toks_closing,List.cons_append,List.nil_append,List.append_assoc] at first ⊢
        rw [GidText.items]
        · rw [first]
          simp only [List.head?, Option.some.injEq, reduceCtorEq, ↓reduceIte, comma]
          rw [others] <;> rfl
        all_goals nofun

theorem fields_compactPieces (fs : List (Ref × Syn)) (rest : List Tok) :
    Gives (GidText.fields (toks (fieldPieces fs) ++ .rbrace :: rest)) fs rest := by
  cases fs with
  | nil => exact ⟨by simp [fieldPieces], by simp [fieldPieces,GidText.fields]⟩
  | cons x fs =>
    obtain ⟨l,v⟩ := x
    have shape : toks (fieldPieces ((l,v)::fs)) ++ .rbrace :: rest =
        l.tok :: .colon :: (toks (synPieces v) ++
          .comma :: (toks (fieldPieces fs) ++ .rbrace :: rest)) := by simp [fieldPieces]
    obtain ⟨_,first⟩ := value_compactPieces v (.comma :: (toks (fieldPieces fs) ++ .rbrace :: rest))
    obtain ⟨_,others⟩ := fields_compactPieces fs rest
    rw [shape]
    refine ⟨by simp; omega, ?_⟩
    cases l <;>
      · simp only [Ref.tok]
        rw [GidText.fields]
        · simp only [Ref.of?]; rw [first]; simp only [comma]; rw [others]
        · nofun
end

private theorem toks_zeroIndent (ps : List Piece) : toks (ps.map zeroIndent) = toks ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [zeroIndent,toks,ih]

private theorem envelope_compactRoot (f : File) (root : Option Syn) :
    envelope { f with root := none }
      (toks ((match root with
          | some r => [.line 0,.tok (.text "root"),.tok .colon,.space] ++ synPieces r ++ [.tok .comma]
          | none => []) ++ [.line 0,.tok .rbrace,.line 0])) = .ok { f with root := root } := by
  cases root with
  | none => simp [envelope]
  | some r =>
    obtain ⟨_,read⟩ := value_compactPieces r [.comma,.rbrace]
    have shape : toks (([.line 0,.tok (.text "root"),.tok .colon,.space] ++ synPieces r ++ [.tok .comma]) ++
        [.line 0,.tok .rbrace,.line 0]) = .text "root" :: .colon :: (toks (synPieces r) ++ [.comma,.rbrace]) := by simp
    show envelope _ (toks (([.line 0,.tok (.text "root"),.tok .colon,.space] ++ synPieces r ++ [.tok .comma]) ++
        [.line 0,.tok .rbrace,.line 0])) = _
    rw [shape,envelope.eq_def]
    simp only [String.reduceEq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [read]
    simp [comma,envelope]

theorem read_filePieces (f : File) : File.read (toks (filePieces f)) = .ok f := by
  obtain ⟨bs,cs,root⟩ := f
  let last := toks ((match root with
      | some r => [.line 0,.tok (.text "root"),.tok .colon,.space] ++ synPieces r ++ [.tok .comma]
      | none => []) ++ [Piece.line 0,.tok .rbrace,.line 0])
  let middle := Tok.comma :: .text "cells" :: .colon :: .lbrace ::
    (toks (fieldPieces cs) ++ .rbrace :: .comma :: last)
  have shape : toks (filePieces ⟨bs,cs,root⟩) =
      .lbrace :: .text "binders" :: .colon :: .lbrace :: (toks (bindersPieces bs) ++ .rbrace :: middle) := by
    cases root <;> simp [filePieces,middle,last,toks_zeroIndent,List.append_assoc]
  obtain ⟨_,readBinders⟩ := binders_pieces bs middle
  obtain ⟨_,readCells⟩ := fields_compactPieces cs (.comma :: last)
  rw [shape,File.read,envelope]
  simp only [↓reduceIte]
  rw [readBinders]
  simp only [middle,comma]
  rw [envelope]
  simp only [String.reduceEq, ↓reduceIte]
  rw [readCells]
  simp only [comma,List.nil_append]
  exact envelope_compactRoot ⟨bs,cs,none⟩ root

/- Position omissions remove no names. The arbitrary-indent old pieces
   are already known to use only checked aliases. -/
mutual
private theorem synPieces_name (v : Syn) (i : Nat) (n : String)
    (h : Piece.tok (.name n) ∈ synPieces v) : Piece.tok (.name n) ∈ v.pieces i := by
  cases v with
  | ref r => simpa [synPieces,Syn.pieces] using h
  | blob bs => simpa [synPieces,Syn.pieces] using h
  | text s => simpa [synPieces,Syn.pieces] using h
  | list xs =>
    simp only [synPieces,List.mem_cons,List.mem_append] at h
    simp only [Syn.pieces,List.mem_cons,List.mem_append]
    rcases h with (open_ | inside) | close
    · cases open_
    · exact Or.inl (Or.inr (itemPieces_name (canonical xs) xs (i+2) n inside))
    · cases closing_names close
  | record fs =>
    simp only [synPieces,List.mem_cons,List.mem_append] at h
    simp only [Syn.pieces,List.mem_cons,List.mem_append]
    rcases h with (open_ | inside) | close
    · cases open_
    · exact Or.inl (Or.inr (fieldPieces_name fs (i+2) n inside))
    · cases closing_names close

private theorem itemPieces_name (implicitPositions : Bool) (xs : List (Position × Syn))
    (i : Nat) (n : String) (h : Piece.tok (.name n) ∈ itemPieces implicitPositions xs) :
    Piece.tok (.name n) ∈ Syn.itemsPieces i xs := by
  cases xs with
  | nil => simp [itemPieces] at h
  | cons x xs =>
    obtain ⟨p,v⟩ := x
    cases implicitPositions <;>
      simp [itemPieces,Syn.itemsPieces] at h ⊢
    all_goals
      rcases h with inside | later
      · exact Or.inl (synPieces_name v i n inside)
      · exact Or.inr (itemPieces_name _ xs i n later)

private theorem fieldPieces_name (fs : List (Ref × Syn)) (i : Nat) (n : String)
    (h : Piece.tok (.name n) ∈ fieldPieces fs) :
    Piece.tok (.name n) ∈ Syn.fieldsPieces i fs := by
  cases fs with
  | nil => simp [fieldPieces] at h
  | cons x fs =>
    obtain ⟨l,v⟩ := x
    simp only [fieldPieces,Syn.fieldsPieces,List.mem_cons,List.mem_append,List.not_mem_nil,
      or_false,reduceCtorEq,false_or] at h ⊢
    rcases h with (((label | colon) | inside) | comma) | later
    · exact Or.inl (Or.inl (Or.inl (Or.inl label)))
    · cases colon
    · exact Or.inl (Or.inl (Or.inr (synPieces_name v i n inside)))
    · cases comma
    · exact Or.inr (fieldPieces_name fs i n later)
end

private theorem zeroIndent_no_names (ps : List Piece) (n : String)
    (h : Piece.tok (.name n) ∉ ps) : Piece.tok (.name n) ∉ ps.map zeroIndent := by
  intro there
  obtain ⟨p,hp,he⟩ := List.mem_map.mp there
  have same : p = .tok (.name n) := by
    cases p with
    | tok t => exact he
    | line i => cases he
    | space => cases he
  exact h (same ▸ hp)

private theorem filePieces_name (f : File) (n : String)
    (h : Piece.tok (.name n) ∈ filePieces f) : Piece.tok (.name n) ∈ f.pieces := by
  obtain ⟨bs,cs,root⟩ := f
  have noBinder := zeroIndent_no_names (bindersPieces bs) n (bindersPieces_names bs n)
  cases root with
  | none =>
    simp [filePieces,File.pieces,noBinder,bindersPieces_names] at h ⊢
    exact fieldPieces_name cs 4 n h
  | some r =>
    simp [filePieces,File.pieces,noBinder,bindersPieces_names] at h ⊢
    rcases h with cell | rt
    · exact Or.inl (fieldPieces_name cs 4 n cell)
    · exact Or.inr (synPieces_name r 2 n rt)

/-- The local alias choice is immaterial to the exact inverse. -/
def writeImplicitWithNames (d : Document) (table : List (CellId × String)) : String :=
  String.ofList (spell (filePieces (File.withNames d d.cells.toList table)))

theorem load_writeImplicitWithNames (d : Document) (table : List (CellId × String))
    (good : usable table = true) (others : List (String × CellId)) :
    load others (writeImplicitWithNames d table) = .ok d := by
  let file := File.withNames d d.cells.toList table
  let ps := filePieces file
  have names : ∀ n, Piece.tok (.name n) ∈ ps → nameOk n = true :=
    fun n here => File.withNames_names d d.cells.toList table good n (filePieces_name file n here)
  have asTokens : lex (writeImplicitWithNames d table).toList = .ok (toks ps) := by
    rw [writeImplicitWithNames,String.toList_ofList]
    exact lex_spell _ names
  have asTree : read (writeImplicitWithNames d table) = .ok file := by
    simp only [read,asTokens]
    exact read_filePieces _
  simp only [load,asTree]
  exact File.document_withNames d _ table (List.Perm.refl _) good others

theorem writeImplicitWithNames_no_null (d : Document) (table : List (CellId × String))
    (good : usable table = true) : '\x00' ∉ (writeImplicitWithNames d table).toList := by
  rw [writeImplicitWithNames,String.toList_ofList]
  exact spell_no_null _ (fun n here =>
    File.withNames_names d d.cells.toList table good n (filePieces_name _ n here))

/-- Optional compact copy with exact implicit canonical positions and the
    existing bounded stable alias policy; normal Save is unchanged. -/
def writeImplicitPositions (d : Document) : String :=
  writeImplicitWithNames d (aliases d 12)

theorem load_writeImplicitPositions (d : Document) (others : List (String × CellId)) :
    load others (writeImplicitPositions d) = .ok d :=
  load_writeImplicitWithNames d _ (aliases_usable d 12) others

theorem writeImplicitPositions_no_null (d : Document) : '\x00' ∉ (writeImplicitPositions d).toList :=
  writeImplicitWithNames_no_null d _ (aliases_usable d 12)


/-- Strict graph equality boundary. The original reader is the authority,
and no new storage schema is introduced. Reject rather than silently
repair, normalize, discard or generate identities. This check is inclusive
of unreferenced/retired cells and all existing list positions. -/
def writeChecked (d : Document) : Except String String := do
  let s := writeImplicitPositions d
  let restored ← load [] s
  unless equal restored.root d.root && restored.cells.toList == d.cells.toList do
    throw "Implicit-position candidate changed the graph"
  return s

end Progred.GidText.CompactPositions
