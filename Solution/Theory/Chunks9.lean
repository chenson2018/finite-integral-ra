/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Chunks

/-!
# Refutations by lemmas in chunks, with wide copies

The chunks of `Solution.Theory.Chunks` pack a copy of a lemma in a number with one digit in base 8
for each point of the lemma, so that the extension of a lemma by a witness has at most 8 points:
a lemma has at most 7 points. A refutation by the pebble game with 9 pebbles has lemmas on 8
points, whose extensions have 9 points. This file checks chunks whose copies have one digit in
base 16 for each point; everything else is that of `Solution.Theory.Chunks`, and in particular
`CycleCode.Good` is the same, so that chunks of both kinds can use each other's lemmas.

The networks themselves are packed as before, by `CycleCode.codeNet`, which allows 8 points.

A wide copy is packed in a number. In base 16, the digit `x` below 8 is the point of the copy
for the point `x` of the lemma, where the point `n` is the witness; the digit 8 is the point of
the lemma that goes to the witness; the digit 9 is the position of an automorphism of the atoms;
and the digits above it are the position of the lemma.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

variable (C : CycleCode)

/-- The point of a wide packed copy for the point `x` of the lemma. -/
def copyPointW (s x : ℕ) : ℕ := Nat.land (Nat.shiftRight s (Nat.mul 4 x)) 15

/-- The point of the lemma that a wide packed copy sends to the witness. -/
def copyWitnessW (s : ℕ) : ℕ := Nat.land (Nat.shiftRight s 32) 15

/-- `resolveCopy` for wide copies. -/
noncomputable def resolveCopyW (auts : List (List ℕ × List ℕ)) (table len n : ℕ)
    (N : ℕ → ℕ → ℕ) (s : ℕ) : Option (ℕ × ℕ × List ℕ) :=
  force (Nat.shiftRight s 40) fun imp => force (copyWitnessW s) fun w =>
    bif Nat.blt imp len then
      match nthOpt auts (Nat.land (Nat.shiftRight s 36) 15) with
      | some q =>
        force (slotSize table imp) fun m => force (slotCode table imp) fun code =>
          bif Nat.blt w m && Nat.beq (copyPointW s w) n &&
              (RACert.allRange m fun x => (Nat.beq x w || Nat.blt (copyPointW s x) n) &&
                RACert.allRange x fun y => Nat.beq x w || Nat.beq y w ||
                  Nat.beq (RACert.nth 0 q.1 (codeNet code x y))
                    (N (copyPointW s x) (copyPointW s y)))
          then some (m, code, q.1) else none
      | none => none
    else none

/-- `checkExt` for wide copies. -/
noncomputable def checkExtW (s : ℕ) (r : ℕ × ℕ × List ℕ) (lab : List ℕ) : Bool :=
  force (copyWitnessW s) fun w =>
    RACert.allRange r.1 fun y => Nat.beq y w ||
      Nat.beq (RACert.nth 0 r.2.2 (codeNet r.2.1 y w)) (RACert.nth 0 lab (copyPointW s y))

/-- `checkExts` for wide copies. -/
noncomputable def checkExtsW (rs : List (ℕ × Option (ℕ × ℕ × List ℕ))) :
    List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | lab :: labs, si :: sis =>
    (match nthOpt rs si with
      | some (s, some r) => checkExtW s r lab
      | _ => false) && checkExtsW rs labs sis
  | _, _ => false

/-- `checkChunkLemma` for wide copies. -/
noncomputable def checkChunkLemmaW (auts : List (List ℕ × List ℕ)) (mask k table len : ℕ)
    (l : ChunkLemma) : Bool :=
  decide (l.i < l.n) && decide (l.j < l.n) && decide (l.a < C.k) && decide (l.b < C.k) &&
    C.cyc l.a l.b (codeNet l.code l.i l.j) &&
    (RACert.allRange l.n fun x => Nat.beq (codeNet l.code x x) 0 &&
      RACert.allRange l.n fun y => Nat.blt (codeNet l.code x y) k &&
        Nat.beq (codeNet l.code y x) (C.conv (codeNet l.code x y))) &&
    checkExtsW (l.copies.map fun s => (s, resolveCopyW auts table len l.n (codeNet l.code) s))
      (partialsF mask k C.conv (codeNet l.code) l.i l.j l.a l.b l.n) l.by'

/-- `checkChunk` for wide copies. -/
noncomputable def checkChunkW (auts : List (List ℕ × List ℕ)) (prev : List (List (ℕ × ℕ)))
    (refs imports : List (ℕ × ℕ)) (ls : List ChunkLemma) : Bool :=
  (auts.all fun q => C.isAut q.1 q.2) && checkImports prev refs imports &&
    force (packKnown imports) fun table => force imports.length fun len =>
      force C.mask fun mask => force C.k fun k =>
        checkPacked table len imports 0 && ls.all (C.checkChunkLemmaW auts mask k table len)

variable {C}

private theorem cond_none {α : Type} {c : Bool} {x : Option α} {b : α}
    (h : (bif c then x else none) = some b) : c = true ∧ x = some b := by
  cases c
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

private theorem resolveCopyW_spec {auts : List (List ℕ × List ℕ)} {known : List (ℕ × ℕ)}
    {table len n : ℕ} (htab : ∀ i < len, (slotSize table i, slotCode table i) ∈ known)
    {N : ℕ → ℕ → ℕ} {s m code : ℕ} {t : List ℕ}
    (h : resolveCopyW auts table len n N s = some (m, code, t)) :
    (m, code) ∈ known ∧ (∃ t', (t, t') ∈ auts) ∧ copyPointW s (copyWitnessW s) = n ∧
      ∀ x < m, (x = copyWitnessW s ∨ copyPointW s x < n) ∧ ∀ y < x,
        x = copyWitnessW s ∨ y = copyWitnessW s ∨
          t.getD (codeNet code x y) 0 = N (copyPointW s x) (copyPointW s y) := by
  simp only [resolveCopyW, force_eq] at h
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

private theorem exists_checkExtW {rs : List (ℕ × Option (ℕ × ℕ × List ℕ))} :
    ∀ (labs : List (List ℕ)) (sis : List ℕ), checkExtsW rs labs sis = true →
      ∀ lab ∈ labs, ∃ s r, (s, some r) ∈ rs ∧ checkExtW s r lab = true
  | [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp [checkExtsW] at h
  | lab :: labs, si :: sis, h, lab', hlab' => by
    simp only [checkExtsW, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hlab' with rfl | hlab'
    · have h₁ := h.1
      split at h₁
      · next s r hrs => exact ⟨s, r, mem_of_nthOpt hrs, h₁⟩
      · exact absurd h₁ (by simp)
    · exact exists_checkExtW labs sis h.2 lab' hlab'

private theorem not_embeds_of_copyW (hC : C.Lawful) {X : Type} (R : C.Rep X)
    {auts : List (List ℕ × List ℕ)} (ha : ∀ q ∈ auts, C.isAut q.1 q.2 = true)
    {known : List (ℕ × ℕ)} (hk : ∀ p ∈ known, C.Good p) {table len n : ℕ}
    (htab : ∀ i < len, (slotSize table i, slotCode table i) ∈ known) {N : ℕ → ℕ → ℕ}
    (hN : ∀ x < n, N x x = 0 ∧ ∀ y < n, N x y < C.k ∧ N y x = C.conv (N x y))
    {lab : List ℕ} {s : ℕ} {r : ℕ × ℕ × List ℕ}
    (hr : resolveCopyW auts table len n N s = some r) (he : checkExtW s r lab = true) :
    ¬R.Embeds (n + 1) (C.addPoint n N lab) := by
  obtain ⟨m, code, t⟩ := r
  obtain ⟨hmem, ⟨t', hau⟩, hw, hall⟩ := resolveCopyW_spec htab hr
  simp only [checkExtW, force_eq, RACert.allRange_iff, Bool.or_eq_true, Nat.beq_eq,
    RACert.nth_eq_getD] at he
  have haut := ha (t, t') hau
  have ht0 := (isAut_spec haut).1
  obtain ⟨hdead, hvalid⟩ := hk (m, code) hmem
  -- the labels of the copy are the images of the labels of the lemma
  have key : ∀ x < m, ∀ y < m, copyPointW s x ≤ n ∧
      t.getD (codeNet code x y) 0 = C.addPoint n N lab (copyPointW s x) (copyPointW s y) := by
    intro x hx y hy
    have le (z : ℕ) (hz : z < m) : copyPointW s z ≤ n := by
      rcases (hall z hz).1 with rfl | h
      · exact hw.le
      · exact h.le
    refine ⟨le x hx, ?_⟩
    by_cases hxw : x = copyWitnessW s
    · by_cases hyw : y = copyWitnessW s
      · rw [hxw, hyw, (hvalid _ (hxw ▸ hx)).1, ht0, hw]
        simp [addPoint]
      · have hyn := ((hall y hy).1).resolve_left hyw
        have hconv : codeNet code (copyWitnessW s) y =
            C.conv (codeNet code y (copyWitnessW s)) :=
          ((hvalid y hy).2 _ (hxw ▸ hx)).2
        rw [hxw, hw, hconv, isAut_conv hC haut ((hvalid y hy).2 _ (hxw ▸ hx)).1,
          (he y hy).resolve_left hyw]
        simp [addPoint, hyn]
    · have hxn := ((hall x hx).1).resolve_left hxw
      by_cases hyw : y = copyWitnessW s
      · rw [hyw, hw, (he x hx).resolve_left hxw]
        simp [addPoint, hxn]
      · have hyn := ((hall y hy).1).resolve_left hyw
        have hE : C.addPoint n N lab (copyPointW s x) (copyPointW s y) =
            N (copyPointW s x) (copyPointW s y) := by simp [addPoint, hxn, hyn]
        rw [hE]
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · exact (((hall x hx).2 y hlt).resolve_left hxw).resolve_left hyw
        · rw [(hvalid y hy).1, ht0, (hN _ hxn).1]
        · rw [((hvalid y hy).2 x hx).2, isAut_conv hC haut ((hvalid y hy).2 x hx).1,
            (((hall y hy).2 x hgt).resolve_left hyw).resolve_left hxw,
            ((hN _ hyn).2 _ hxn).2]
  rintro ⟨p, hp⟩
  refine hdead X (R.aut haut) ⟨fun x => p (copyPointW s x), fun x hx y hy => ?_⟩
  change t'.getD (R.L (p (copyPointW s x)) (p (copyPointW s y))) 0 = codeNet code x y
  rw [hp _ (Nat.lt_succ_of_le (key x hx y hy).1) _ (Nat.lt_succ_of_le (key y hy x hx).1),
    ← (key x hx y hy).2]
  exact ((isAut_spec haut).2.2 _ ((hvalid x hx).2 y hy).1).2.2.1

private theorem good_of_checkChunkLemmaW (hC : C.Lawful) {auts : List (List ℕ × List ℕ)}
    (ha : ∀ q ∈ auts, C.isAut q.1 q.2 = true) {known : List (ℕ × ℕ)}
    (hk : ∀ p ∈ known, C.Good p) {table len : ℕ}
    (htab : ∀ i < len, (slotSize table i, slotCode table i) ∈ known) {l : ChunkLemma}
    (h : C.checkChunkLemmaW auts C.mask C.k table len l = true) : C.Good (l.n, l.code) := by
  simp only [checkChunkLemmaW, Bool.and_eq_true, decide_eq_true_eq, RACert.allRange_iff,
    Nat.blt_eq, Nat.beq_eq, partialsF_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hi, hj⟩, hla⟩, hlb⟩, hab⟩, hval⟩, h⟩ := h
  refine ⟨fun X R hN => ?_, hval⟩
  obtain ⟨lab, hlab, hE⟩ := R.exists_embeds_addPoint hC hi hj hla hlb hab hN
  obtain ⟨s, r, hrs, he⟩ := exists_checkExtW _ _ h lab hlab
  obtain ⟨s', -, hs'⟩ := List.mem_map.mp hrs
  simp only [Prod.mk.injEq] at hs'
  obtain ⟨rfl, hr⟩ := hs'
  exact not_embeds_of_copyW hC R ha hk htab hval hr he hE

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

/-- The networks of the lemmas of a chunk that passes `checkChunkW` are lemmas, that is, well
formed and dead, when the networks of the earlier chunks are. -/
theorem dead_of_checkChunkW (hC : C.Lawful) {auts : List (List ℕ × List ℕ)}
    {prev : List (List (ℕ × ℕ))} {refs imports : List (ℕ × ℕ)} {ls : List ChunkLemma}
    (hprev : ∀ L ∈ prev, ∀ p ∈ L, C.Good p)
    (h : C.checkChunkW auts prev refs imports ls = true) :
    ∀ p ∈ ls.map (fun l => (l.n, l.code)), C.Good p := by
  simp only [checkChunkW, force_eq, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ha, himp⟩, htab, hls⟩ := h
  have hk : ∀ p ∈ imports, C.Good p := fun p hp => by
    obtain ⟨L, hL, hpL⟩ := mem_of_checkImports refs imports himp p hp
    exact hprev L hL p hpL
  have htab' := fun i hi => mem_of_checkPacked imports 0 htab i (Nat.zero_le i) hi
  intro p hp
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
  exact good_of_checkChunkLemmaW hC ha hk htab' (hls l hl)

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The networks of the lemmas of a chunk that passes `CycleCode.checkChunkW` are dead, when the
networks of the earlier chunks are. -/
theorem dead_of_checkChunkW {g : Finset (Cycle (Fin s) (Fin n))}
    (inst : LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n)))))
    {auts : List (List ℕ × List ℕ)} {prev : List (List (ℕ × ℕ))} {refs imports : List (ℕ × ℕ)}
    {ls : List CycleCode.ChunkLemma} (hprev : ∀ L ∈ prev, ∀ p ∈ L, (codeOf inst).Good p)
    (h : (codeOf inst).checkChunkW auts prev refs imports ls = true) :
    ∀ p ∈ ls.map (fun l => (l.n, l.code)), (codeOf inst).Good p :=
  CycleCode.dead_of_checkChunkW (cycleCodeSound g).lawful hprev h

end IntegralAtom

end Cslib.RelationAlgebra
