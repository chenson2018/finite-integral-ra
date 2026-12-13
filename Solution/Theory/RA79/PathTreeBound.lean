/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathComponent

/-!
# Bounds for the two parts and their union

Within a component the index of a vertex is enough to identify it.
On one side alone it suffices to know the pair of consecutive indices
to which a path vertex belongs, with one further slot for the extra leaf.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} [Nonempty X] {b : ℕ}

theorem countSlots {T : Type*} (k : Blue b) (no : ¬ HasSix M b)
    (f : T → Node M b) (inj : Function.Injective f)
    (r : ℕ → ℕ → ℕ) (s t : ℕ)
    (size : ∀ {c m extra v}, PathOrder (M := M) (b := b) c m extra v →
      ∀ i < m + extra.toNat, r m i < t ∧ (Single c → r m i < s))
    (dist : ∀ {c m extra v}, PathOrder (M := M) (b := b) c m extra v →
      ∀ i < m + extra.toNat, ∀ j < m + extra.toNat, ∀ x y,
        v i = f x → v j = f y → r m i = r m j → i = j) :
    Nat.card T ≤ Nat.card {c : Part M b // Single c} * s +
      Nat.card {c : Part M b // ¬ Single c} * t := by
  classical
  have := node_finite M k
  choose m extra v a using component_order k no
  let c (x : T) := (graph M b).connectedComponentMk (f x)
  choose i lt eq using fun x ↦ (a (c x)).covers (f x) rfl
  let slot (x : T) := r (m (c x)) (i x)
  have bound x := size (a (c x)) _ (lt x)
  have unique (x y : T) (e : c x = c y) (h : slot x = slot y) : x = y := by
    have l := lt y
    have u := eq y
    unfold slot at h
    rw [← e] at l u h
    have g := dist (a (c x)) _ (lt x) _ l x y (eq x) u h
    exact inj ((eq x).symm.trans (g.symm ▸ u))
  let tag (x : T) : ({d : Part M b // Single d} × Fin s) ⊕
      ({d : Part M b // ¬ Single d} × Fin t) :=
    if h : Single (c x) then .inl (⟨c x,h⟩,⟨slot x,(bound x).2 h⟩)
    else .inr (⟨c x,h⟩,⟨slot x,(bound x).1⟩)
  have hi : Function.Injective tag := by
    intro x y h
    unfold tag at h
    split_ifs at h <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
      Subtype.mk.injEq,Fin.mk.injEq] at h
    · exact unique x y h.1 h.2
    exact unique x y h.1 h.2
  simpa only [Nat.card_sum,Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective tag hi

theorem node_bound (k : Blue b) (no : ¬ HasSix M b) : Nat.card (Node M b) ≤ 27 := by
  have slots := countSlots k no id Function.injective_id (fun _ i ↦ i) 2 9
    (fun a i h ↦ ⟨h.trans_le (a.size k no).1,fun e ↦ h.trans_eq ((a.size k no).2 e)⟩)
    (fun _ _ _ _ _ _ _ _ _ h ↦ h)
  have := component_count k no
  omega

theorem vertex_bound (k : Blue b) (no : ¬ HasSix M b) : Nat.card (Vertex M b) ≤ 15 := by
  let r (m i : ℕ) := if i = m then 4 else i / 2
  suffices Nat.card (Vertex M b) ≤ Nat.card {c : Part M b // Single c} * 1 +
      Nat.card {c : Part M b // ¬ Single c} * 5 by
    have := component_count k no
    omega
  refine countSlots k no Sum.inl (fun _ _ ↦ Sum.inl.inj) r 1 5 ?_ ?_
  · intro c m extra v a i h
    have full := a.size k no
    have len := a.length
    have small := (a.single k no).mp
    unfold r
    split <;> exact ⟨by omega,fun s ↦ by have := small s; have := full.2 s; omega⟩
  intro c m extra v a i hi j hj x y u w same
  have h := (a.shapes k no).2.1
  have pi := a.index hi
  have pj := a.index hj
  unfold r at same
  split_ifs at same <;> try omega
  by_contra ne
  have diff := a.main.parity_ne (i := i) (j := j) k (by omega) (by omega) (by omega)
  rw [u,w] at diff
  exact diff rfl

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
