/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Refutation
public import Solution.Cert.Prim

/-!
# Refutations by lemmas in several parts

A refutation by lemmas, as in `Solution.Theory.Refutation`, is a list of networks that occur in
no representation, each with a cycle to witness and, for every extension of the network by a
witness, a copy of an earlier lemma in the extension. This file checks such a refutation in
several parts, the *chunks*, so that a long refutation is spread over several theorems, which are
checked separately, and it allows a copy of a lemma up to an automorphism of the atoms.

A chunk lists the lemmas of earlier chunks that it uses, each by the position of its chunk among
the earlier chunks and its position in that chunk, together with the network that is found
there. Its own lemmas refer only to these. `CycleCode.checkChunk` checks a chunk, and
`CycleCode.dead_of_checkChunk` concludes that the networks of its lemmas are well formed and
dead, that is, occur in no representation, when the networks of the earlier chunks are. The
network on a single point occurs in every representation on a nonempty set, so the algebra is
not representable when that network is dead: `IntegralAtom.not_representable_of_dead`.

An automorphism of the atoms is a permutation of the atoms that preserves the cycles. The image
of a dead network under an automorphism is dead, since the image of a representation is a
representation.

## The checks

The checker is evaluated by the kernel, where every step costs several microseconds, so it is
written to need few steps.

* The networks that a chunk uses are packed in one number, `packKnown`, so that looking one up
  takes a fixed number of steps. That the number has the networks at the right places is checked
  and not proved, by `checkPacked`.
* The extensions of a network are enumerated by `partialsF`, which is `partials` written with
  recursors and with the functions on natural numbers that the kernel computes directly.
* A copy of a lemma in an extension has a part that does not involve the witness and is the same
  for all the extensions that use the copy. This part is checked once, in `resolveCopy`, and only
  the edges to the witness are checked for every extension, in `checkExt`.
* Every lemma is checked to be well formed: its labels are atoms, a pair of equal points has
  the identity atom, and converse pairs have converse labels. So for a copy only the pairs
  `(x, y)` with `y < x` are compared.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

variable (C : CycleCode)

/-- The network with the packed table of labels `code`: the label of the edge from `x` to `y` is
the digit `8 * x + y` in base 8. -/
def codeNet (code : ℕ) : ℕ → ℕ → ℕ := fun x y =>
  Nat.land (Nat.shiftRight code (Nat.mul 3 (Nat.add (Nat.mul 8 x) y))) 7

/-- A network, given by its number of points and its packed table of labels, is dead when it
occurs in no representation. -/
def Dead (p : ℕ × ℕ) : Prop := ∀ (X : Type) (R : C.Rep X), ¬R.Embeds p.1 (codeNet p.2)

/-- A network is well formed when its labels are atoms, the label of a pair of equal points is
the identity atom, and the label of a pair is the converse of the label of the converse pair. -/
def Valid (p : ℕ × ℕ) : Prop :=
  ∀ x < p.1, codeNet p.2 x x = 0 ∧
    ∀ y < p.1, codeNet p.2 x y < C.k ∧ codeNet p.2 y x = C.conv (codeNet p.2 x y)

/-- A lemma: a well formed network that is dead. -/
def Good (p : ℕ × ℕ) : Prop := C.Dead p ∧ C.Valid p

/-- Whether the lists `t` and `t'` give a permutation of the atoms and its inverse that fix the
identity atom and preserve the cycles. -/
def isAut (t t' : List ℕ) : Bool :=
  (t.getD 0 0 == 0) && (t'.getD 0 0 == 0) &&
    (List.range C.k).all fun a =>
      decide (t.getD a 0 < C.k) && decide (t'.getD a 0 < C.k) &&
      (t'.getD (t.getD a 0) 0 == a) && (t.getD (t'.getD a 0) 0 == a) &&
      (List.range C.k).all fun b => (List.range C.k).all fun c =>
        (C.cyc (t.getD a 0) (t.getD b 0) (t.getD c 0) == C.cyc a b c) &&
        (C.cyc (t'.getD a 0) (t'.getD b 0) (t'.getD c 0) == C.cyc a b c)

variable {C}

theorem isAut_spec {t t' : List ℕ} (h : C.isAut t t' = true) :
    t.getD 0 0 = 0 ∧ t'.getD 0 0 = 0 ∧ ∀ a < C.k,
      t.getD a 0 < C.k ∧ t'.getD a 0 < C.k ∧ t'.getD (t.getD a 0) 0 = a ∧
      t.getD (t'.getD a 0) 0 = a ∧ ∀ b < C.k, ∀ c < C.k,
        C.cyc (t.getD a 0) (t.getD b 0) (t.getD c 0) = C.cyc a b c ∧
        C.cyc (t'.getD a 0) (t'.getD b 0) (t'.getD c 0) = C.cyc a b c := by
  simp only [isAut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, fun a ha => ⟨(h.2 a ha).1.1.1.1, (h.2 a ha).1.1.1.2, (h.2 a ha).1.1.2,
    (h.2 a ha).1.2, fun b hb c hc => (h.2 a ha).2 b hb c hc⟩⟩

/-- An automorphism of the atoms commutes with the converse. -/
theorem isAut_conv (hC : C.Lawful) {t t' : List ℕ} (h : C.isAut t t' = true) {a : ℕ}
    (ha : a < C.k) : t.getD (C.conv a) 0 = C.conv (t.getD a 0) := by
  obtain ⟨h0, -, hall⟩ := isAut_spec h
  have h₁ := ((hall a ha).2.2.2.2 (C.conv a) (hC.conv_lt ha) 0 hC.pos).1
  rw [h0, (hC.cyc_zero ha (hC.conv_lt ha)).mpr rfl] at h₁
  exact (hC.cyc_zero (hall a ha).1 (hall _ (hC.conv_lt ha)).1).mp h₁

/-- The image of a representation under the inverse of an automorphism of the atoms. -/
def Rep.aut {X : Type*} (R : C.Rep X) {t t' : List ℕ} (h : C.isAut t t' = true) : C.Rep X where
  L x y := t'.getD (R.L x y) 0
  lt x y := ((isAut_spec h).2.2 _ (R.lt x y)).2.1
  eq_zero_iff x y := by
    obtain ⟨h0, h0', hall⟩ := isAut_spec h
    refine ⟨fun hz => (R.eq_zero_iff x y).mp ?_, fun hxy => ?_⟩
    · have := (hall _ (R.lt x y)).2.2.2.1
      rw [hz, h0] at this
      exact this.symm
    · rw [(R.eq_zero_iff x y).mpr hxy, h0']
  cyc x y z := by
    obtain ⟨-, -, hall⟩ := isAut_spec h
    rw [((hall _ (R.lt x z)).2.2.2.2 _ (R.lt z y) _ (R.lt x y)).2]
    exact R.cyc x y z
  wit x y a b ha hb hab := by
    obtain ⟨-, -, hall⟩ := isAut_spec h
    have hc := (hall _ (R.lt x y)).2.1
    have h₁ := ((hall a ha).2.2.2.2 b hb _ hc).1
    rw [(hall _ (R.lt x y)).2.2.2.1, hab] at h₁
    obtain ⟨z, hz₁, hz₂⟩ := R.wit x y _ _ (hall a ha).1 (hall b hb).1 h₁
    exact ⟨z, by rw [hz₁, (hall a ha).2.2.1], by rw [hz₂, (hall b hb).2.2.1]⟩

variable (C)

/-- A lemma of a chunk: a network, given by its number of points and its packed table of labels,
the cycle `(a, b, c)` to witness on its edge `i → j`, a list of copies of lemmas that the chunk
uses, and for each consistent labelling of the edges to the witness, in lexicographic order, the
position of a copy in that list that the extension contains.

A copy is packed in a number. In base 8, the digit `x` below 8 is the point of the copy for the
point `x` of the lemma, where the point `n` is the witness; the digit 8 is the point of the lemma
that goes to the witness; the digit 9 is the position of an automorphism of the atoms; and the
digits above it are the position of the lemma. The copy is of the image of the network of the
lemma under the automorphism. -/
structure ChunkLemma where
  /-- The number of points of the network. -/
  n : ℕ
  /-- The table of labels of the network, as for `codeNet`. -/
  code : ℕ
  /-- The source of the edge. -/
  i : ℕ
  /-- The target of the edge. -/
  j : ℕ
  /-- The label of the edge from `i` to the witness. -/
  a : ℕ
  /-- The label of the edge from the witness to `j`. -/
  b : ℕ
  /-- The copies of lemmas in the extensions, packed in numbers. -/
  copies : List ℕ
  /-- For each extension, the position of a copy. -/
  by' : List ℕ

/-- The point of a packed copy for the point `x` of the lemma. -/
def copyPoint (s x : ℕ) : ℕ := Nat.land (Nat.shiftRight s (Nat.mul 3 x)) 7

/-- The point of the lemma that a packed copy sends to the witness. -/
def copyWitness (s : ℕ) : ℕ := Nat.land (Nat.shiftRight s 24) 7

/-- Reduce a number and pass it on as a literal, so that the kernel does not meet the expression
of the number again. -/
noncomputable def force {γ : Type} (r : ℕ) (k : ℕ → γ) : γ :=
  Nat.rec (motive := fun _ => γ) (k 0) (fun n _ => k n) (Nat.add r 1)

theorem force_eq {γ : Type} (r : ℕ) (k : ℕ → γ) : force r k = k r := rfl

/-- The entry of a list at a position, by direct recursion. -/
noncomputable def nthOpt {α : Type} (l : List α) : ℕ → Option α :=
  List.rec (motive := fun _ => ℕ → Option α) (fun _ => none)
    (fun x _ ih i => Nat.rec (motive := fun _ => Option α) (some x) (fun j _ => ih j) i) l

theorem mem_of_nthOpt {α : Type} {x : α} : ∀ {l : List α} {i : ℕ}, nthOpt l i = some x → x ∈ l
  | [], _, h => by simp [nthOpt] at h
  | y :: l, 0, h => by
    change some y = some x at h
    exact Option.some.inj h ▸ List.mem_cons_self
  | y :: l, i + 1, h => by
    change nthOpt l i = some x at h
    exact List.mem_cons_of_mem y (mem_of_nthOpt h)

/-- The networks of a list packed in one number: the network at the position `i` has its number
of points in the bits from `256 * i + 192` and its table in the 192 bits from `256 * i`. -/
noncomputable def packKnown (known : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun p _ acc => Nat.lor (Nat.shiftLeft acc 256) (Nat.lor (Nat.shiftLeft p.1 192) p.2)) known

/-- The number of points of the network at the position `i` of a packed list. -/
def slotSize (table i : ℕ) : ℕ := Nat.land (Nat.shiftRight table (Nat.add (Nat.mul 256 i) 192)) 63

/-- The table of the network at the position `i` of a packed list. -/
def slotCode (table i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight table (Nat.mul 256 i))
    6277101735386680763835789423207666416102355444464034512895

/-- Check that a number packs the networks of a list of length `len`, from the position `o`
on. This is checked and not proved, which is shorter. -/
noncomputable def checkPacked (table len : ℕ) (known : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun o => Nat.beq o len)
    (fun p _ ih o => Nat.beq (slotSize table o) p.1 &&
      (Nat.beq (slotCode table o) p.2 && ih (Nat.succ o))) known

theorem mem_of_checkPacked {table len : ℕ} : ∀ (known : List (ℕ × ℕ)) (o : ℕ),
    checkPacked table len known o = true → ∀ i, o ≤ i → i < len →
      (slotSize table i, slotCode table i) ∈ known
  | [], o, h, i, hoi, hi => by
    change Nat.beq o len = true at h
    rw [Nat.beq_eq] at h
    omega
  | p :: known, o, h, i, hoi, hi => by
    change (Nat.beq (slotSize table o) p.1 &&
      (Nat.beq (slotCode table o) p.2 && checkPacked table len known (o + 1))) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rcases Nat.eq_or_lt_of_le hoi with rfl | hlt
    · rw [h.1, h.2.1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem p (mem_of_checkPacked known (o + 1) h.2.2 i hlt hi)

/-- Whether `(a, b, c)` is a cycle of the code with the mask `mask` and `k` atoms, computed
directly. -/
noncomputable def cycF (mask k a b c : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask (Nat.add (Nat.mul (Nat.add (Nat.mul a k) b) k) c)) 1) 1

theorem cycF_eq (a b c : ℕ) : cycF C.mask C.k a b c = C.cyc a b c := by
  change Nat.beq ((C.mask >>> ((a * C.k + b) * C.k + c)) &&& 1) 1 =
    C.mask.testBit ((a * C.k + b) * C.k + c)
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq,
    Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

/-- `okLabel`, computed directly. -/
noncomputable def okF (mask k : ℕ) (conv : ℕ → ℕ) (N : ℕ → ℕ → ℕ) (i j a b : ℕ) (l : List ℕ)
    (t x : ℕ) : Bool :=
  (!Nat.beq t i || Nat.beq x a) && (!Nat.beq t j || Nat.beq (conv x) b) &&
    RACert.allRange t fun s => cycF mask k (N s t) x (RACert.nth 0 l s)

theorem okF_eq (N : ℕ → ℕ → ℕ) (i j a b : ℕ) (l : List ℕ) (t x : ℕ) :
    okF C.mask C.k C.conv N i j a b l t x = C.okLabel N i j a b l t x := by
  have hb (u v : ℕ) : Nat.beq u v = false ↔ ¬u = v := by rw [← Bool.not_eq_true, Nat.beq_eq]
  rw [Bool.eq_iff_iff]
  simp only [okF, okLabel, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq,
    decide_eq_true_eq, decide_eq_false_iff_not, RACert.allRange_iff, List.all_eq_true,
    List.mem_range, cycF_eq, RACert.nth_eq_getD, hb]

/-- The labellings that extend the labelling `l` of the edges from the points below `t` by a
label of the edge from the point `t`, followed by `tail`. -/
noncomputable def extendF (mask k : ℕ) (conv : ℕ → ℕ) (N : ℕ → ℕ → ℕ) (i j a b t : ℕ)
    (l : List ℕ) (tail : List (List ℕ)) : List (List ℕ) :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun acc => acc)
    (fun x ih acc => ih (bif okF mask k conv N i j a b l t x then (l ++ [x]) :: acc else acc)) k
    tail

/-- `partials`, computed directly. -/
noncomputable def partialsF (mask k : ℕ) (conv : ℕ → ℕ) (N : ℕ → ℕ → ℕ) (i j a b : ℕ) :
    ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ => List (List ℕ)) [[]]
    (fun t prev => List.rec (motive := fun _ => List (List ℕ)) []
      (fun l _ ih => extendF mask k conv N i j a b t l ih) prev)

private theorem extendF_eq (ok : ℕ → Bool) (l : List ℕ) : ∀ (k : ℕ) (tail : List (List ℕ)),
    Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun acc => acc)
      (fun x ih acc => ih (bif ok x then (l ++ [x]) :: acc else acc)) k tail =
    ((List.range k).filterMap fun x => if ok x then some (l ++ [x]) else none) ++ tail
  | 0, tail => by simp
  | k + 1, tail => by
    change Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun acc => acc)
      (fun x ih acc => ih (bif ok x then (l ++ [x]) :: acc else acc)) k
        (bif ok k then (l ++ [k]) :: tail else tail) = _
    rw [extendF_eq ok l k, List.range_succ, List.filterMap_append]
    cases hk : ok k <;> simp [hk]

theorem partialsF_eq (N : ℕ → ℕ → ℕ) (i j a b : ℕ) :
    ∀ t, partialsF C.mask C.k C.conv N i j a b t = C.partials N i j a b t
  | 0 => rfl
  | t + 1 => by
    change List.rec (motive := fun _ => List (List ℕ)) []
      (fun l _ ih => extendF C.mask C.k C.conv N i j a b t l ih)
        (partialsF C.mask C.k C.conv N i j a b t) = _
    rw [partialsF_eq N i j a b t, partials]
    induction C.partials N i j a b t with
    | nil => rfl
    | cons l ls ih =>
      change extendF C.mask C.k C.conv N i j a b t l _ = _
      rw [ih, extendF, extendF_eq, List.flatMap_cons]
      simp only [okF_eq]

/-- The lemma and the automorphism of a packed copy of a lemma in the extensions of the network
`N` on `n` points, when the part of the copy that does not involve the witness is right: the
number of points and the table of the lemma, and the automorphism. The lemmas are packed in
`table`, and there are `len` of them. Only the pairs `(x, y)` with `y < x` are compared, since
both networks are well formed. -/
noncomputable def resolveCopy (auts : List (List ℕ × List ℕ)) (table len n : ℕ) (N : ℕ → ℕ → ℕ)
    (s : ℕ) : Option (ℕ × ℕ × List ℕ) :=
  force (Nat.shiftRight s 30) fun imp => force (copyWitness s) fun w =>
    bif Nat.blt imp len then
      match nthOpt auts (Nat.land (Nat.shiftRight s 27) 7) with
      | some q =>
        force (slotSize table imp) fun m => force (slotCode table imp) fun code =>
          bif Nat.blt w m && Nat.beq (copyPoint s w) n &&
              (RACert.allRange m fun x => (Nat.beq x w || Nat.blt (copyPoint s x) n) &&
                RACert.allRange x fun y => Nat.beq x w || Nat.beq y w ||
                  Nat.beq (RACert.nth 0 q.1 (codeNet code x y))
                    (N (copyPoint s x) (copyPoint s y)))
          then some (m, code, q.1) else none
      | none => none
    else none

/-- Check the part of a copy that involves the witness, whose edges from the points of the
network are labelled by `lab`: the edges to the witness, since those from the witness have the
converse labels in both networks. -/
noncomputable def checkExt (s : ℕ) (r : ℕ × ℕ × List ℕ) (lab : List ℕ) : Bool :=
  force (copyWitness s) fun w =>
    RACert.allRange r.1 fun y => Nat.beq y w ||
      Nat.beq (RACert.nth 0 r.2.2 (codeNet r.2.1 y w)) (RACert.nth 0 lab (copyPoint s y))

/-- Check that each extension contains the copy at the position that is given for it. -/
noncomputable def checkExts (rs : List (ℕ × Option (ℕ × ℕ × List ℕ))) :
    List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | lab :: labs, si :: sis =>
    (match nthOpt rs si with
      | some (s, some r) => checkExt s r lab
      | _ => false) && checkExts rs labs sis
  | _, _ => false

/-- Check a lemma of a chunk, given the packed networks that the chunk uses, and the mask and
the number of atoms of the code: its network is well formed, and each of its extensions contains
a copy of one of these networks. -/
noncomputable def checkChunkLemma (auts : List (List ℕ × List ℕ)) (mask k table len : ℕ)
    (l : ChunkLemma) : Bool :=
  decide (l.i < l.n) && decide (l.j < l.n) && decide (l.a < C.k) && decide (l.b < C.k) &&
    C.cyc l.a l.b (codeNet l.code l.i l.j) &&
    (RACert.allRange l.n fun x => Nat.beq (codeNet l.code x x) 0 &&
      RACert.allRange l.n fun y => Nat.blt (codeNet l.code x y) k &&
        Nat.beq (codeNet l.code y x) (C.conv (codeNet l.code x y))) &&
    checkExts (l.copies.map fun s => (s, resolveCopy auts table len l.n (codeNet l.code) s))
      (partialsF mask k C.conv (codeNet l.code) l.i l.j l.a l.b l.n) l.by'

/-- Check that the networks `imports` are found at the positions `refs` of the earlier chunks:
a position is the position of a chunk in `prev` and a position in that chunk. -/
noncomputable def checkImports (prev : List (List (ℕ × ℕ))) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | r :: rs, p :: ps =>
    Nat.blt 0 p.1 && Nat.beq (RACert.nth (0, 0) (RACert.nth [] prev r.1) r.2).1 p.1 &&
      Nat.beq (RACert.nth (0, 0) (RACert.nth [] prev r.1) r.2).2 p.2 && checkImports prev rs ps
  | _, _ => false

/-- Check a chunk: the automorphisms, the networks that it uses from the earlier chunks, and its
lemmas. -/
noncomputable def checkChunk (auts : List (List ℕ × List ℕ)) (prev : List (List (ℕ × ℕ)))
    (refs imports : List (ℕ × ℕ)) (ls : List ChunkLemma) : Bool :=
  (auts.all fun q => C.isAut q.1 q.2) && checkImports prev refs imports &&
    force (packKnown imports) fun table => force imports.length fun len =>
      force C.mask fun mask => force C.k fun k =>
        checkPacked table len imports 0 && ls.all (C.checkChunkLemma auts mask k table len)

variable {C}

private theorem cond_none {α : Type} {c : Bool} {x : Option α} {b : α}
    (h : (bif c then x else none) = some b) : c = true ∧ x = some b := by
  cases c
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

private theorem resolveCopy_spec {auts : List (List ℕ × List ℕ)} {known : List (ℕ × ℕ)}
    {table len n : ℕ} (htab : ∀ i < len, (slotSize table i, slotCode table i) ∈ known)
    {N : ℕ → ℕ → ℕ} {s m code : ℕ} {t : List ℕ}
    (h : resolveCopy auts table len n N s = some (m, code, t)) :
    (m, code) ∈ known ∧ (∃ t', (t, t') ∈ auts) ∧ copyPoint s (copyWitness s) = n ∧
      ∀ x < m, (x = copyWitness s ∨ copyPoint s x < n) ∧ ∀ y < x,
        x = copyWitness s ∨ y = copyWitness s ∨
          t.getD (codeNet code x y) 0 = N (copyPoint s x) (copyPoint s y) := by
  simp only [resolveCopy, force_eq] at h
  split at h
  · next q hq =>
    obtain ⟨hlen, h⟩ := cond_none h
    obtain ⟨hc, h⟩ := cond_none h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
      RACert.allRange_iff, RACert.nth_eq_getD] at hc
    obtain ⟨⟨-, hw⟩, hall⟩ := hc
    rw [Nat.blt_eq] at hlen
    exact ⟨htab _ hlen, ⟨q.2, mem_of_nthOpt hq⟩, hw,
      fun x hx => ⟨(hall x hx).1, fun y hy => by
        rcases (hall x hx).2 y hy with (h | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)⟩⟩
  · exact absurd (cond_none h).2 (by simp)

private theorem exists_checkExt {rs : List (ℕ × Option (ℕ × ℕ × List ℕ))} :
    ∀ (labs : List (List ℕ)) (sis : List ℕ), checkExts rs labs sis = true →
      ∀ lab ∈ labs, ∃ s r, (s, some r) ∈ rs ∧ checkExt s r lab = true
  | [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp [checkExts] at h
  | lab :: labs, si :: sis, h, lab', hlab' => by
    simp only [checkExts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hlab' with rfl | hlab'
    · have h₁ := h.1
      split at h₁
      · next s r hrs => exact ⟨s, r, mem_of_nthOpt hrs, h₁⟩
      · exact absurd h₁ (by simp)
    · exact exists_checkExt labs sis h.2 lab' hlab'

private theorem not_embeds_of_copy (hC : C.Lawful) {X : Type} (R : C.Rep X)
    {auts : List (List ℕ × List ℕ)} (ha : ∀ q ∈ auts, C.isAut q.1 q.2 = true)
    {known : List (ℕ × ℕ)} (hk : ∀ p ∈ known, C.Good p) {table len n : ℕ}
    (htab : ∀ i < len, (slotSize table i, slotCode table i) ∈ known) {N : ℕ → ℕ → ℕ}
    (hN : ∀ x < n, N x x = 0 ∧ ∀ y < n, N x y < C.k ∧ N y x = C.conv (N x y))
    {lab : List ℕ} {s : ℕ} {r : ℕ × ℕ × List ℕ}
    (hr : resolveCopy auts table len n N s = some r) (he : checkExt s r lab = true) :
    ¬R.Embeds (n + 1) (C.addPoint n N lab) := by
  obtain ⟨m, code, t⟩ := r
  obtain ⟨hmem, ⟨t', hau⟩, hw, hall⟩ := resolveCopy_spec htab hr
  simp only [checkExt, force_eq, RACert.allRange_iff, Bool.or_eq_true, Nat.beq_eq,
    RACert.nth_eq_getD] at he
  have haut := ha (t, t') hau
  have ht0 := (isAut_spec haut).1
  obtain ⟨hdead, hvalid⟩ := hk (m, code) hmem
  -- the labels of the copy are the images of the labels of the lemma
  have key : ∀ x < m, ∀ y < m, copyPoint s x ≤ n ∧
      t.getD (codeNet code x y) 0 = C.addPoint n N lab (copyPoint s x) (copyPoint s y) := by
    intro x hx y hy
    have le (z : ℕ) (hz : z < m) : copyPoint s z ≤ n := by
      rcases (hall z hz).1 with rfl | h
      · exact hw.le
      · exact h.le
    refine ⟨le x hx, ?_⟩
    by_cases hxw : x = copyWitness s
    · by_cases hyw : y = copyWitness s
      · rw [hxw, hyw, (hvalid _ (hxw ▸ hx)).1, ht0, hw]
        simp [addPoint]
      · have hyn := ((hall y hy).1).resolve_left hyw
        have hconv : codeNet code (copyWitness s) y = C.conv (codeNet code y (copyWitness s)) :=
          ((hvalid y hy).2 _ (hxw ▸ hx)).2
        rw [hxw, hw, hconv, isAut_conv hC haut ((hvalid y hy).2 _ (hxw ▸ hx)).1,
          (he y hy).resolve_left hyw]
        simp [addPoint, hyn]
    · have hxn := ((hall x hx).1).resolve_left hxw
      by_cases hyw : y = copyWitness s
      · rw [hyw, hw, (he x hx).resolve_left hxw]
        simp [addPoint, hxn]
      · have hyn := ((hall y hy).1).resolve_left hyw
        have hE : C.addPoint n N lab (copyPoint s x) (copyPoint s y) =
            N (copyPoint s x) (copyPoint s y) := by simp [addPoint, hxn, hyn]
        rw [hE]
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · exact (((hall x hx).2 y hlt).resolve_left hxw).resolve_left hyw
        · rw [(hvalid y hy).1, ht0, (hN _ hxn).1]
        · rw [((hvalid y hy).2 x hx).2, isAut_conv hC haut ((hvalid y hy).2 x hx).1,
            (((hall y hy).2 x hgt).resolve_left hyw).resolve_left hxw,
            ((hN _ hyn).2 _ hxn).2]
  rintro ⟨p, hp⟩
  refine hdead X (R.aut haut) ⟨fun x => p (copyPoint s x), fun x hx y hy => ?_⟩
  change t'.getD (R.L (p (copyPoint s x)) (p (copyPoint s y))) 0 = codeNet code x y
  rw [hp _ (Nat.lt_succ_of_le (key x hx y hy).1) _ (Nat.lt_succ_of_le (key y hy x hx).1),
    ← (key x hx y hy).2]
  exact ((isAut_spec haut).2.2 _ ((hvalid x hx).2 y hy).1).2.2.1

private theorem good_of_checkChunkLemma (hC : C.Lawful) {auts : List (List ℕ × List ℕ)}
    (ha : ∀ q ∈ auts, C.isAut q.1 q.2 = true) {known : List (ℕ × ℕ)}
    (hk : ∀ p ∈ known, C.Good p) {table len : ℕ}
    (htab : ∀ i < len, (slotSize table i, slotCode table i) ∈ known) {l : ChunkLemma}
    (h : C.checkChunkLemma auts C.mask C.k table len l = true) : C.Good (l.n, l.code) := by
  simp only [checkChunkLemma, Bool.and_eq_true, decide_eq_true_eq, RACert.allRange_iff,
    Nat.blt_eq, Nat.beq_eq, partialsF_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hi, hj⟩, hla⟩, hlb⟩, hab⟩, hval⟩, h⟩ := h
  refine ⟨fun X R hN => ?_, hval⟩
  obtain ⟨lab, hlab, hE⟩ := R.exists_embeds_addPoint hC hi hj hla hlb hab hN
  obtain ⟨s, r, hrs, he⟩ := exists_checkExt _ _ h lab hlab
  obtain ⟨s', -, hs'⟩ := List.mem_map.mp hrs
  simp only [Prod.mk.injEq] at hs'
  obtain ⟨rfl, hr⟩ := hs'
  exact not_embeds_of_copy hC R ha hk htab hval hr he hE

private theorem mem_of_nth {α : Type} {d : α} {l : List α} {i : ℕ}
    (h : RACert.nth d l i ≠ d) : RACert.nth d l i ∈ l := by
  rw [RACert.nth_eq_getD, List.getD_eq_getElem?_getD] at h ⊢
  cases hi : l[i]? with
  | none =>
    rw [hi] at h
    exact absurd rfl h
  | some x => exact List.mem_of_getElem? hi

private theorem mem_of_checkImports {prev : List (List (ℕ × ℕ))} :
    ∀ (refs imports : List (ℕ × ℕ)), checkImports prev refs imports = true →
      ∀ p ∈ imports, ∃ L ∈ prev, p ∈ L
  | [], [], _, _, hp => by simp at hp
  | [], _ :: _, h, _, _ => by simp [checkImports] at h
  | _ :: _, [], h, _, _ => by simp [checkImports] at h
  | r :: rs, q :: qs, h, p, hp => by
    simp only [checkImports, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · have heq : RACert.nth (0, 0) (RACert.nth [] prev r.1) r.2 = p := Prod.ext h.1.1.2 h.1.2
      have hne : RACert.nth (0, 0) (RACert.nth [] prev r.1) r.2 ≠ (0, 0) := by
        rw [heq]
        intro h0
        rw [h0] at h
        exact absurd h.1.1.1 (lt_irrefl 0)
      have hL : RACert.nth [] prev r.1 ≠ [] := fun hnil => hne (by rw [hnil]; rfl)
      exact ⟨_, mem_of_nth hL, heq ▸ mem_of_nth hne⟩
    · exact mem_of_checkImports rs qs h.2 p hp

/-- The networks of the lemmas of a chunk that passes `checkChunk` are lemmas, that is, well
formed and dead, when the networks of the earlier chunks are. -/
theorem dead_of_checkChunk (hC : C.Lawful) {auts : List (List ℕ × List ℕ)}
    {prev : List (List (ℕ × ℕ))} {refs imports : List (ℕ × ℕ)} {ls : List ChunkLemma}
    (hprev : ∀ L ∈ prev, ∀ p ∈ L, C.Good p)
    (h : C.checkChunk auts prev refs imports ls = true) :
    ∀ p ∈ ls.map (fun l => (l.n, l.code)), C.Good p := by
  simp only [checkChunk, force_eq, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ha, himp⟩, htab, hls⟩ := h
  have hk : ∀ p ∈ imports, C.Good p := fun p hp => by
    obtain ⟨L, hL, hpL⟩ := mem_of_checkImports refs imports himp p hp
    exact hprev L hL p hpL
  have htab' := fun i hi => mem_of_checkPacked imports 0 htab i (Nat.zero_le i) hi
  intro p hp
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
  exact good_of_checkChunkLemma hC ha hk htab' (hls l hl)

theorem dead_nil : ∀ L ∈ ([] : List (List (ℕ × ℕ))), ∀ p ∈ L, C.Good p := by simp

theorem dead_cons {L : List (ℕ × ℕ)} {prev : List (List (ℕ × ℕ))} (h : ∀ p ∈ L, C.Good p)
    (hprev : ∀ L ∈ prev, ∀ p ∈ L, C.Good p) : ∀ L' ∈ L :: prev, ∀ p ∈ L', C.Good p := by
  intro L' hL'
  rcases List.mem_cons.mp hL' with rfl | hL'
  · exact h
  · exact hprev L' hL'

/-- A code for which the network on a single point is dead has no network on a nonempty type. -/
theorem not_rep_of_dead_point (h : C.Good (1, 0)) {X : Type} [Nonempty X] (R : C.Rep X) :
    False := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine h.1 X R ⟨fun _ => x, fun a ha b hb => ?_⟩
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  exact (R.L_self x).trans (by
    change _ = (0 >>> _) &&& 7
    simp)

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The code of the cycles of an atom structure that is given by its cycles. -/
abbrev codeOf {g : Finset (Cycle (Fin s) (Fin n))}
    (_ : LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) : CycleCode :=
  cycleCode g

/-- The networks of the lemmas of a chunk that passes `CycleCode.checkChunk` are dead, when the
networks of the earlier chunks are. -/
theorem dead_of_checkChunk {g : Finset (Cycle (Fin s) (Fin n))}
    (inst : LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n)))))
    {auts : List (List ℕ × List ℕ)} {prev : List (List (ℕ × ℕ))} {refs imports : List (ℕ × ℕ)}
    {ls : List CycleCode.ChunkLemma} (hprev : ∀ L ∈ prev, ∀ p ∈ L, (codeOf inst).Good p)
    (h : (codeOf inst).checkChunk auts prev refs imports ls = true) :
    ∀ p ∈ ls.map (fun l => (l.n, l.code)), (codeOf inst).Good p :=
  CycleCode.dead_of_checkChunk (cycleCodeSound g).lawful hprev h

/-- The complex algebra of `ofCycles g` is not representable when the network on a single point
is dead. -/
theorem not_representable_of_dead {g : Finset (Cycle (Fin s) (Fin n))}
    [inst : LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (h : (codeOf inst).Good (1, 0)) :
    ¬Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  intro hr
  obtain ⟨X, _, ⟨R⟩⟩ := (cycleCodeSound g).representable_iff.mp hr
  exact CycleCode.not_rep_of_dead_point h R

end IntegralAtom

end Cslib.RelationAlgebra
