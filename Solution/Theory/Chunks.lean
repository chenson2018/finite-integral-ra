/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Refutation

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
`CycleCode.dead_of_checkChunk` concludes that the networks of its lemmas are dead, that is,
occur in no representation, when the networks of the earlier chunks are. The network on a single
point occurs in every representation on a nonempty set, so the algebra is not representable when
that network is dead: `IntegralAtom.not_representable_of_dead`.

An automorphism of the atoms is a permutation of the atoms that preserves the cycles. The image
of a dead network under an automorphism is dead, since the image of a representation is a
representation.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

variable (C : CycleCode)

/-- The network with the packed table of labels `code`: the label of the edge from `x` to `y` is
the digit `8 * x + y` in base 8. -/
def codeNet (code : ℕ) : ℕ → ℕ → ℕ := fun x y => (code >>> (3 * (8 * x + y))) &&& 7

/-- A network, given by its number of points and its packed table of labels, is dead when it
occurs in no representation. -/
def Dead (p : ℕ × ℕ) : Prop := ∀ (X : Type) (R : C.Rep X), ¬R.Embeds p.1 (codeNet p.2)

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
def copyPoint (s x : ℕ) : ℕ := (s >>> (3 * x)) &&& 7

/-- The point of the lemma that a packed copy sends to the witness. -/
def copyWitness (s : ℕ) : ℕ := (s >>> 24) &&& 7

/-- The lemma and the automorphism of a packed copy of a lemma in the extensions of the network
`N` on `n` points, when the part of the copy that does not involve the witness is right: the
number of points and the table of the lemma, and the automorphism. -/
def resolveCopy (auts : List (List ℕ × List ℕ)) (known : List (ℕ × ℕ)) (n : ℕ) (N : ℕ → ℕ → ℕ)
    (s : ℕ) : Option (ℕ × ℕ × List ℕ) :=
  match known[s >>> 30]?, auts[(s >>> 27) &&& 7]? with
  | some (m, code), some (t, _) =>
    if decide (copyWitness s < m) && (copyPoint s (copyWitness s) == n) &&
        (t.getD (codeNet code (copyWitness s) (copyWitness s)) 0 == 0) &&
        ((List.range m).all fun x => (x == copyWitness s || decide (copyPoint s x < n)) &&
          (List.range m).all fun y => decide (codeNet code x y < C.k) &&
            (x == copyWitness s || y == copyWitness s ||
              t.getD (codeNet code x y) 0 == N (copyPoint s x) (copyPoint s y)))
    then some (m, code, t) else none
  | _, _ => none

/-- Check the part of a copy that involves the witness, whose edges from the points of the
network are labelled by `lab`. -/
def checkExt (s : ℕ) (r : ℕ × ℕ × List ℕ) (lab : List ℕ) : Bool :=
  (List.range r.1).all fun y => y == copyWitness s ||
    (r.2.2.getD (codeNet r.2.1 y (copyWitness s)) 0 == lab.getD (copyPoint s y) 0) &&
    (r.2.2.getD (codeNet r.2.1 (copyWitness s) y) 0 == C.conv (lab.getD (copyPoint s y) 0))

/-- Check that each extension contains the copy at the position that is given for it. -/
def checkExts (rs : List (ℕ × Option (ℕ × ℕ × List ℕ))) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | lab :: labs, si :: sis =>
    (match rs[si]? with
      | some (s, some r) => C.checkExt s r lab
      | _ => false) && checkExts rs labs sis
  | _, _ => false

/-- Check a lemma of a chunk, given the networks that the chunk uses. -/
def checkChunkLemma (auts : List (List ℕ × List ℕ)) (known : List (ℕ × ℕ)) (l : ChunkLemma) :
    Bool :=
  decide (l.i < l.n) && decide (l.j < l.n) && decide (l.a < C.k) && decide (l.b < C.k) &&
    C.cyc l.a l.b (codeNet l.code l.i l.j) &&
    C.checkExts (l.copies.map fun s => (s, C.resolveCopy auts known l.n (codeNet l.code) s))
      (C.partials (codeNet l.code) l.i l.j l.a l.b l.n) l.by'

/-- Check that the networks `imports` are found at the positions `refs` of the earlier chunks:
a position is the position of a chunk in `prev` and a position in that chunk. -/
def checkImports (prev : List (List (ℕ × ℕ))) : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | r :: rs, p :: ps => ((prev[r.1]?).bind (·[r.2]?) == some p) && checkImports prev rs ps
  | _, _ => false

/-- Check a chunk: the automorphisms, the networks that it uses from the earlier chunks, and its
lemmas. -/
def checkChunk (auts : List (List ℕ × List ℕ)) (prev : List (List (ℕ × ℕ)))
    (refs imports : List (ℕ × ℕ)) (ls : List ChunkLemma) : Bool :=
  (auts.all fun q => C.isAut q.1 q.2) && checkImports prev refs imports &&
    ls.all (C.checkChunkLemma auts imports)

variable {C}

private theorem resolveCopy_spec {auts : List (List ℕ × List ℕ)} {known : List (ℕ × ℕ)} {n : ℕ}
    {N : ℕ → ℕ → ℕ} {s m code : ℕ} {t : List ℕ}
    (h : C.resolveCopy auts known n N s = some (m, code, t)) :
    (m, code) ∈ known ∧ (∃ t', (t, t') ∈ auts) ∧ copyPoint s (copyWitness s) = n ∧
      t.getD (codeNet code (copyWitness s) (copyWitness s)) 0 = 0 ∧
      ∀ x < m, (x = copyWitness s ∨ copyPoint s x < n) ∧ ∀ y < m, codeNet code x y < C.k ∧
        (x = copyWitness s ∨ y = copyWitness s ∨
          t.getD (codeNet code x y) 0 = N (copyPoint s x) (copyPoint s y)) := by
  unfold resolveCopy at h
  split at h
  · next m' code' t₁ t₂ hm hau =>
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.all_eq_true, List.mem_range] at hc
      exact ⟨List.mem_of_getElem? hm, ⟨t₂, List.mem_of_getElem? hau⟩, hc.1.1.2, hc.1.2,
        fun x hx => ⟨(hc.2 x hx).1, fun y hy => ⟨((hc.2 x hx).2 y hy).1, by
          rcases ((hc.2 x hx).2 y hy).2 with (h | h) | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr h)⟩⟩⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

private theorem exists_checkExt {rs : List (ℕ × Option (ℕ × ℕ × List ℕ))} :
    ∀ (labs : List (List ℕ)) (sis : List ℕ), C.checkExts rs labs sis = true →
      ∀ lab ∈ labs, ∃ s r, (s, some r) ∈ rs ∧ C.checkExt s r lab = true
  | [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp [checkExts] at h
  | lab :: labs, si :: sis, h, lab', hlab' => by
    simp only [checkExts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hlab' with rfl | hlab'
    · have h₁ := h.1
      split at h₁
      · next s r hrs => exact ⟨s, r, List.mem_of_getElem? hrs, h₁⟩
      · exact absurd h₁ (by simp)
    · exact exists_checkExt labs sis h.2 lab' hlab'

private theorem not_embeds_of_copy {X : Type} (R : C.Rep X)
    {auts : List (List ℕ × List ℕ)} (ha : ∀ q ∈ auts, C.isAut q.1 q.2 = true)
    {known : List (ℕ × ℕ)} (hk : ∀ p ∈ known, C.Dead p) {n : ℕ} {N : ℕ → ℕ → ℕ}
    {lab : List ℕ} {s : ℕ} {r : ℕ × ℕ × List ℕ}
    (hr : C.resolveCopy auts known n N s = some r) (he : C.checkExt s r lab = true) :
    ¬R.Embeds (n + 1) (C.addPoint n N lab) := by
  obtain ⟨m, code, t⟩ := r
  obtain ⟨hmem, ⟨t', hau⟩, hw, hww, hall⟩ := resolveCopy_spec hr
  simp only [checkExt, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at he
  have haut := ha (t, t') hau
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
      · rw [hxw, hyw, hww, hw]
        simp [addPoint]
      · have hyn := ((hall y hy).1).resolve_left hyw
        rw [hxw, hw, ((he y hy).resolve_left hyw).2]
        simp [addPoint, hyn]
    · have hxn := ((hall x hx).1).resolve_left hxw
      by_cases hyw : y = copyWitness s
      · rw [hyw, hw, ((he x hx).resolve_left hxw).1]
        simp [addPoint, hxn]
      · have hyn := ((hall y hy).1).resolve_left hyw
        rw [(((hall x hx).2 y hy).2.resolve_left hxw).resolve_left hyw]
        simp [addPoint, hxn, hyn]
  rintro ⟨p, hp⟩
  refine hk (m, code) hmem X (R.aut haut) ⟨fun x => p (copyPoint s x), fun x hx y hy => ?_⟩
  change t'.getD (R.L (p (copyPoint s x)) (p (copyPoint s y))) 0 = codeNet code x y
  rw [hp _ (Nat.lt_succ_of_le (key x hx y hy).1) _ (Nat.lt_succ_of_le (key y hy x hx).1),
    ← (key x hx y hy).2]
  exact ((isAut_spec haut).2.2 _ ((hall x hx).2 y hy).1).2.2.1

private theorem dead_of_checkChunkLemma (hC : C.Lawful) {auts : List (List ℕ × List ℕ)}
    (ha : ∀ q ∈ auts, C.isAut q.1 q.2 = true) {known : List (ℕ × ℕ)}
    (hk : ∀ p ∈ known, C.Dead p) {l : ChunkLemma}
    (h : C.checkChunkLemma auts known l = true) : C.Dead (l.n, l.code) := by
  simp only [checkChunkLemma, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi, hj⟩, hla⟩, hlb⟩, hab⟩, h⟩ := h
  intro X R hN
  obtain ⟨lab, hlab, hE⟩ := R.exists_embeds_addPoint hC hi hj hla hlb hab hN
  obtain ⟨s, r, hrs, he⟩ := exists_checkExt _ _ h lab hlab
  obtain ⟨s', -, hs'⟩ := List.mem_map.mp hrs
  simp only [Prod.mk.injEq] at hs'
  obtain ⟨rfl, hr⟩ := hs'
  exact not_embeds_of_copy R ha hk hr he hE

private theorem mem_of_checkImports {prev : List (List (ℕ × ℕ))} :
    ∀ (refs imports : List (ℕ × ℕ)), checkImports prev refs imports = true →
      ∀ p ∈ imports, ∃ L ∈ prev, p ∈ L
  | [], [], _, _, hp => by simp at hp
  | [], _ :: _, h, _, _ => by simp [checkImports] at h
  | _ :: _, [], h, _, _ => by simp [checkImports] at h
  | r :: rs, q :: qs, h, p, hp => by
    simp only [checkImports, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨L, hL, hpL⟩ := Option.bind_eq_some_iff.mp h.1
      exact ⟨L, List.mem_of_getElem? hL, List.mem_of_getElem? hpL⟩
    · exact mem_of_checkImports rs qs h.2 p hp

/-- The networks of the lemmas of a chunk that passes `checkChunk` are dead, when the networks
of the earlier chunks are. -/
theorem dead_of_checkChunk (hC : C.Lawful) {auts : List (List ℕ × List ℕ)}
    {prev : List (List (ℕ × ℕ))} {refs imports : List (ℕ × ℕ)} {ls : List ChunkLemma}
    (hprev : ∀ L ∈ prev, ∀ p ∈ L, C.Dead p)
    (h : C.checkChunk auts prev refs imports ls = true) :
    ∀ p ∈ ls.map (fun l => (l.n, l.code)), C.Dead p := by
  simp only [checkChunk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ha, himp⟩, hls⟩ := h
  have hk : ∀ p ∈ imports, C.Dead p := fun p hp => by
    obtain ⟨L, hL, hpL⟩ := mem_of_checkImports refs imports himp p hp
    exact hprev L hL p hpL
  intro p hp
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
  exact dead_of_checkChunkLemma hC ha hk (hls l hl)

theorem dead_nil : ∀ L ∈ ([] : List (List (ℕ × ℕ))), ∀ p ∈ L, C.Dead p := by simp

theorem dead_cons {L : List (ℕ × ℕ)} {prev : List (List (ℕ × ℕ))} (h : ∀ p ∈ L, C.Dead p)
    (hprev : ∀ L ∈ prev, ∀ p ∈ L, C.Dead p) : ∀ L' ∈ L :: prev, ∀ p ∈ L', C.Dead p := by
  intro L' hL'
  rcases List.mem_cons.mp hL' with rfl | hL'
  · exact h
  · exact hprev L' hL'

/-- A code for which the network on a single point is dead has no network on a nonempty type. -/
theorem not_rep_of_dead_point (h : C.Dead (1, 0)) {X : Type} [Nonempty X] (R : C.Rep X) :
    False := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine h X R ⟨fun _ => x, fun a ha b hb => ?_⟩
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  exact (R.L_self x).trans (by simp [codeNet])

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
    {ls : List CycleCode.ChunkLemma} (hprev : ∀ L ∈ prev, ∀ p ∈ L, (codeOf inst).Dead p)
    (h : (codeOf inst).checkChunk auts prev refs imports ls = true) :
    ∀ p ∈ ls.map (fun l => (l.n, l.code)), (codeOf inst).Dead p :=
  CycleCode.dead_of_checkChunk (cycleCodeSound g).lawful hprev h

/-- The complex algebra of `ofCycles g` is not representable when the network on a single point
is dead. -/
theorem not_representable_of_dead {g : Finset (Cycle (Fin s) (Fin n))}
    [inst : LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (h : (codeOf inst).Dead (1, 0)) :
    ¬Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  intro hr
  obtain ⟨X, _, ⟨R⟩⟩ := (cycleCodeSound g).representable_iff.mp hr
  exact CycleCode.not_rep_of_dead_point h R

end IntegralAtom

end Cslib.RelationAlgebra
