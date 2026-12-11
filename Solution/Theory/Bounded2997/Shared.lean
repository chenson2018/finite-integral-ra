/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.Sketch

/-!
# Shared outside points of the far points of $2997_{3013}$

Some charts of the far points of a point `x` in a representation of $2997_{3013}$ force pairs of
far points to share an outside neighbour: two far points that are not adjacent and have no common
far neighbour are joined by a path of length two through a point that is not far (`Pairs`,
`Pairs.Valid`). Such a point has exactly these two far neighbours, so the shared points of
distinct pairs are distinct (`selectShared`). The points around `x` then have names (`Name`):
the root, its neighbours, the far points, the shared points (`joint`) and the remaining outside
neighbours of each far point (`privatePt`). A `SharedFrame` names all points so; the atoms from
the root to the outside points are given by a `Profile`, after sorting the private neighbours of
each far point by their atom from the root (`sortedSeq`).

The method is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset

structure Pairs (f k : ℕ) where
  lo : Fin k → Fin f
  hi : Fin k → Fin f

def Pairs.Valid {f k : ℕ} (P : Pairs f k) (g : ℕ) :=
  (∀ j, P.lo j < P.hi j ∧ edge g (P.lo j) (P.hi j) = false ∧
    ∀ w : Fin f, edge g (P.lo j) w = false ∨ edge g (P.hi j) w = false) ∧
  ∀ j l, P.lo j = P.lo l → P.hi j = P.hi l → j = l
instance {f k} (P : Pairs f k) (g) : Decidable (P.Valid g) := by unfold Pairs.Valid; infer_instance

def Pairs.inc {f k} (P : Pairs f k) (i : Fin f) (j : Fin k) := P.lo j = i ∨ P.hi j = i
instance {f k} (P : Pairs f k) (i j) : Decidable (P.inc i j) := by unfold Pairs.inc; infer_instance
def Pairs.count {f k} (P : Pairs f k) (i : Fin f) := (univ.filter (P.inc i)).card
def privateCount {f k} (P : Pairs f k) (g : ℕ) (i : Fin f) :=
  (sketchShape f g).lengths i - P.count i

structure Selection {X : Type} [Fintype X] [DecidableEq X] {R : C.Rep X}
    {x : X} {f k g : ℕ} (H : Selections R x (sketchShape f g)) (P : Pairs f k) where
  point : Fin k → X
  inject : Function.Injective point
  exterior : ∀ j, point j ∉ shell R x 4
  meets : ∀ (i : Fin f) j, point j ∈ shell R (H.far.val i) 3 ↔ P.inc i j
  rest : ∀ i : Fin f, Seq ((shell R (H.far.val i) 3 \ shell R x 4) \ univ.image point)
      (privateCount P g i)

theorem selectShared {X : Type} [Fintype X] [DecidableEq X] {R : C.Rep X}
    {x : X} {f k g : ℕ} (H : Selections R x (sketchShape f g)) (P : Pairs f k) (ok : P.Valid g) :
    Nonempty (Selection H P) := by
  classical
  let F := shell R x 4
  let N := fun z => shell R z 3
  let a (i : Fin f) := H.far.val i
  have ai : Function.Injective a := fun i j e => Fin.ext (H.far.inj i i.isLt j j.isLt e)
  have af (i : Fin f) : a i ∈ F := H.far.mem i i.isLt
  have ed (i j : Fin f) : a j ∈ N (a i) ↔ edge g i j = true := by
    simpa [a, N, shell, sketchShape] using H.edges i i.isLt j j.isLt
  let G := geometry R x
  have chooseW (j : Fin k) : ∃ w, w ∉ F ∧ w ∈ N (a (P.lo j)) ∧ w ∈ N (a (P.hi j)) := by
    have rule := ok.1 j
    rcases G.short _ (af (P.lo j)) _ (af (P.hi j)) with e | hit | ⟨w, one, two⟩
    · exact (ne_of_lt rule.1 (ai e)).elim
    · exact Bool.noConfusion (((ed _ _).1 hit).symm.trans rule.2.1)
    · refine ⟨w, ?_, one, (G.symm _ _).1 two⟩
      intro wf
      obtain ⟨t, ht, et⟩ := H.far.onto w wf
      have et' : a ⟨t, ht⟩ = w := et
      rcases rule.2.2 ⟨t, ht⟩ with p | p
      · exact Bool.noConfusion (p.symm.trans ((ed _ _).1 (et' ▸ one)))
      · exact Bool.noConfusion (p.symm.trans ((ed _ _).1 (et' ▸ (G.symm _ _).1 two)))
  choose w outer lo hi using chooseW
  have pair (j : Fin k) : N (w j) ∩ F={a (P.lo j), a (P.hi j)} := by
    have sub : {a (P.lo j), a (P.hi j)} ⊆ N (w j) ∩ F := by
      apply insert_subset
      · exact mem_inter.mpr ⟨(G.symm _ _).1 (lo j), af _⟩
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.symm _ _).1 (hi j), af _⟩)
    have ne := fun e => (ne_of_lt (ok.1 j).1) (ai e)
    exact (eq_of_subset_of_card_le sub (by rw [card_pair ne]; exact G.outside _ (outer j))).symm
  have inc (i : Fin f) (j : Fin k) : w j ∈ N (a i) ↔ P.inc i j := by
    rw [G.symm]
    have eq : a i ∈ N (w j) ↔ a i ∈ N (w j) ∩ F := (and_iff_left (af i)).symm.trans mem_inter.symm
    rw [eq, pair]
    simp [Pairs.inc, ai.eq_iff, eq_comm]
  have inj : Function.Injective w := by
    intro j l e
    have h (i : Fin f) : P.inc i j ↔ P.inc i l := by rw [←inc, ←inc, e]
    have one := (h (P.lo j)).1 (Or.inl rfl)
    have two := (h (P.hi j)).1 (Or.inr rfl)
    have jlt := (ok.1 j).1; have llt := (ok.1 l).1
    rcases one with p | p <;> rcases two with q | q
    · exact (ne_of_lt jlt (p.symm.trans q)).elim
    · exact ok.2 _ _ p.symm q.symm
    · rw [p, q] at llt; exact (lt_asymm jlt llt).elim
    · exact (ne_of_lt jlt (p.symm.trans q)).elim
  let ext (i : Fin f) := N (a i) \ F
  have length (i : Fin f) : (ext i).card = (sketchShape f g).lengths i := by
    let Q := H.out i i.isLt
    let u (j : Fin ((sketchShape f g).lengths i)) : ↑(ext i) := ⟨Q.val j, Q.mem j j.isLt⟩
    have bij : Function.Bijective u := by
      refine ⟨fun j l e => Fin.ext (Q.inj _ j.isLt _ l.isLt (congrArg Subtype.val e)), ?_⟩
      intro z; obtain ⟨j, hj, e⟩ := Q.onto z.val z.property; exact ⟨⟨j, hj⟩, Subtype.ext e⟩
    simpa using (Fintype.card_congr (Equiv.ofBijective u bij)).symm
  have nShared (i : Fin f) : ext i ∩ univ.image w = (univ.filter (P.inc i)).image w := by
    ext z
    simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨zext, j, rfl⟩; exact ⟨j, (inc _ _).1 (mem_sdiff.mp zext).1, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨mem_sdiff.mpr ⟨(inc _ _).2 hj, outer j⟩, j, rfl⟩
  have sz (i : Fin f) : (ext i \ univ.image w).card = privateCount P g i := by
    have h := card_sdiff_add_card_inter (ext i) (univ.image w)
    rw [nShared, card_image_of_injective _ inj, length] at h
    unfold privateCount Pairs.count; omega
  let seq (i : Fin f) := Seq.ofEquiv x (Fintype.equivFinOfCardEq
      (show Fintype.card ↑(ext i \ univ.image w) = privateCount P g i by
        rw [Fintype.card_coe]
        exact sz i)).symm
  exact ⟨⟨w, inj, outer, inc, seq⟩⟩

inductive Name (f k : ℕ) where
  | root | near (i : Fin 5) | far (i : Fin f) | joint (s : Fin k) | privatePt (i : Fin f) (j : ℕ)
  deriving DecidableEq, Repr, Inhabited

structure Profile (f k : ℕ) where
  colors : Fin k → Bool
  low : Fin f → ℕ

def Profile.color {f k} (Q : Profile f k) (u : Name f k) : ℕ :=
  match u with
  | .root => 0 | .near _ => 3 | .far _ => 4
  | .joint s => if Q.colors s then 1 else 2
  | .privatePt i j => if j < Q.low i then 1 else 2

def live {f k} (P : Pairs f k) (g : ℕ) : Name f k → Prop
  | .privatePt i j => j < privateCount P g i
  | _ => True
instance {f k} (P : Pairs f k) (g) (t) : Decidable (live P g t)
    := by cases t <;> dsimp [live] <;> infer_instance

def spoke {f k} (P : Pairs f k) (g : ℕ) (i : Fin f) : Name f k → Prop
  | .far j => edge g i j = true
  | .joint s => P.inc i s
  | .privatePt j _ => i = j
  | _ => False
instance {f k} (P : Pairs f k) (g) (i t) : Decidable (spoke P g i t)
    := by cases t <;> dsimp [spoke] <;> infer_instance

/-- The only unfixed identifications are between private names of different stars. -/
def mayAgree {f k} (u v : Name f k) : Prop :=
  u = v ∨ match u, v with | .privatePt i _, .privatePt j _ => i ≠ j | _, _ => False
instance {f k} (u v : Name f k) : Decidable (mayAgree u v)
    := by unfold mayAgree; cases u <;> cases v <;> infer_instance

structure SharedFrame {X : Type*} {C : CycleCode} (R : C.Rep X) {f k} (P : Pairs f k) (g : ℕ)
    (Q : Profile f k) where
  pt : Name f k → X
  rootColor : ∀ u, live P g u → R.L (pt .root) (pt u) = Q.color u
  nearEdge : ∀ i j, R.L (pt (.near i)) (pt (.near j)) = if i = j then 0 else pent i j
  farEdge : ∀ i j, R.L (pt (.far i)) (pt (.far j)) = 3 ↔ edge g i j = true
  jointEdge : ∀ i s, R.L (pt (.far i)) (pt (.joint s)) = 3 ↔ P.inc i s
  privEdge : ∀ i j, j < privateCount P g i → R.L (pt (.far i)) (pt (.privatePt i j)) = 3
  unique : ∀ u v, live P g u → live P g v → pt u = pt v → mayAgree u v
  covers : ∀ z, ∃ t, live P g t ∧ pt t = z
  nearOnto : ∀ z, R.L (pt .root) z = 3 → ∃ i, pt (.near i) = z
  farOnto : ∀ i z, R.L (pt (.far i)) z = 3 → ∃ t, live P g t ∧ spoke P g i t ∧ pt t = z

/-- Sort a finite set on a two-color key. Equal-key elements remain in arbitrary order. -/
theorem sortedSeq {X : Type*} (T : Finset X) (a : X → ℕ) (base : X)
    (two : ∀ z ∈ T, a z = 1 ∨ a z = 2) :
    ∃ l : ℕ, ∃ S : Seq T T.card, ∀ j, j < T.card → a (S.val j) = if j < l then 1 else 2 := by
  classical
  let A := T.filter (fun z => a z = 1)
  let B := T \ A
  have sub : A ⊆ T := filter_subset _ _
  have size := card_sdiff_add_card_eq_card sub
  change B.card + A.card = T.card at size
  let U := Seq.ofEquiv base (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let V := Seq.ofEquiv base (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let val (j : ℕ) := if j < A.card then U.val j else V.val (j - A.card)
  have right {j : ℕ} (hj : j < T.card) (later : ¬j < A.card) : j - A.card < B.card := by omega
  let seq : Seq T T.card := {
    val := val
    mem := by intro j hj; dsimp [val]; split
              · next h => exact sub (U.mem _ h)
              · next h => exact (mem_sdiff.mp (V.mem _ (right hj h))).1
    inj := by
      intro i hi j hj eq
      dsimp [val] at eq
      split at eq <;> rename_i a₁ <;> split at eq <;> rename_i a₂
      · exact U.inj _ a₁ _ a₂ eq
      · exact ((mem_sdiff.mp (V.mem _ (right hj a₂))).2 (eq ▸ U.mem _ a₁)).elim
      · exact ((mem_sdiff.mp (V.mem _ (right hi a₁))).2 (eq ▸ U.mem _ a₂)).elim
      · have h := V.inj _ (right hi a₁) _ (right hj a₂) eq; omega
    onto := by
      intro z hz
      by_cases ha : z ∈ A
      · obtain ⟨j, hj, eq⟩ := U.onto z ha
        exact ⟨j, by omega, by simpa [val, hj] using eq⟩
      · obtain ⟨j, hj, eq⟩ := V.onto z (mem_sdiff.mpr ⟨hz, ha⟩)
        exact ⟨A.card + j, by omega, by simp [val, eq]⟩ }
  refine ⟨A.card, seq, ?_⟩
  intro j hj
  change a (if j < A.card then U.val j else V.val (j - A.card)) = _
  split <;> rename_i h
  · simpa [h] using (mem_filter.mp (U.mem _ h)).2
  · have v := mem_sdiff.mp (V.mem _ (right hj h))
    have neg : a (V.val (j - A.card)) ≠ 1 := fun e => v.2 (mem_filter.mpr ⟨v.1, e⟩)
    simpa [h] using (two _ v.1).resolve_left neg

end Bounded2997

end Cslib.RelationAlgebra
