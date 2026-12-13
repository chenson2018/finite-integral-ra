/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathWithCells
public import Solution.Theory.RA79.CheckedBounds
public import Solution.Theory.RA79.PathSides

/-!
# Constructing a path numbering with selected isolated edges
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion SimpleGraph
variable {X : Type*} {M : code.Rep X} {b s m n : ℕ} {extra : Bool}
  {c : Part M b} {p : ℕ → Node M b}

theorem Single.order (a : Single c) (k : Blue b) (l : Blue s) :
    ∃ v, PathOrder c 2 false v ∧ side (v 0) = s := by
  obtain ⟨m,e,p,g,u,_,_,t⟩ := forest_shapes M k c
  obtain rfl := u.mp a
  have h : e = false := by cases e <;> simp_all
  subst e
  exact g.orient k l rfl

theorem PathOrder.withCells (a : PathOrder c m extra p) (k : Blue b) (big : 5 ≤ m)
    (f : Fin n ↪ {t : Part M b // Single t}) :
    ∃ V, PathWithCells m extra n V (side (p 0)) ∧
      (∀ i : Fin (m + extra.toNat + 2 * n), i.val < m + extra.toNat → V i = p i.val) ∧
      ∀ x, ((graph M b).connectedComponentMk x = c ∨
        ∃ j, (graph M b).connectedComponentMk x = (f j).val) → ∃ i, V i = x := by
  have no := no_six M k
  have blue := side_blue k (p 0)
  choose q order atZero using fun j ↦ (f j).property.order k blue
  let t := m + extra.toNat
  let I := Fin (t + 2 * n)
  let V (i : I) := if h : i.val < t then p i.val else
    q ⟨(i.val - t) / 2,by have := i.isLt; omega⟩ ((i.val - t) % 2)
  have path (i : I) (hi : i.val < t) : V i = p i.val := dite_eq_left hi
  have pair (i : I) (hi : t ≤ i.val) :
      V i = q ⟨(i.val - t) / 2,by have := i.isLt; omega⟩ ((i.val - t) % 2) :=
    dite_eq_right (by omega)
  have apart (j) : c ≠ (f j).val := by
    intro e
    have eq := (a.single k no).mp (e.symm ▸ (f j).property)
    omega
  have inPair (j) (i : ℕ) (hi : i < 2) : (graph M b).connectedComponentMk (q j i) = (f j).val :=
    (order j).part hi
  have all (x) (h : (graph M b).connectedComponentMk x = c ∨
      ∃ j, (graph M b).connectedComponentMk x = (f j).val) : ∃ i, V i = x := by
    rcases h with g|⟨j,g⟩
    · obtain ⟨i,hi,rfl⟩ := a.covers x g
      refine ⟨⟨i,by change i < t at hi; omega⟩,path _ hi⟩
    obtain ⟨i,hi,rfl⟩ := (order j).covers x g
    change i < 2 at hi
    let z : I := ⟨t + 2 * j.val + i,by omega⟩
    have v : z.val = t + 2 * j.val + i := rfl
    refine ⟨z,?_⟩
    rw [pair z (by omega)]
    congr 1
    · exact Fin.ext (by simp; omega)
    omega
  have same {i j : I} (eq : (graph M b).connectedComponentMk (V i) =
      (graph M b).connectedComponentMk (V j)) :
      (i.val < t ∧ j.val < t) ∨ (t ≤ i.val ∧ t ≤ j.val ∧ (i.val - t) / 2 = (j.val - t) / 2) := by
    by_cases hi : i.val < t
    · rw [path i hi,a.part hi] at eq
      by_cases hj : j.val < t
      · exact .inl ⟨hi,hj⟩
      rw [pair j (by omega),inPair _ _ (by omega)] at eq
      exact (apart _ eq).elim
    rw [pair i (by omega),inPair _ _ (by omega)] at eq
    by_cases hj : j.val < t
    · rw [path j hj,a.part hj] at eq
      exact (apart _ eq.symm).elim
    rw [pair j (by omega),inPair _ _ (by omega)] at eq
    exact .inr ⟨by omega,by omega,congrArg Fin.val (f.injective (Subtype.ext eq))⟩
  refine ⟨V,⟨blue,?_,?_,?_,?_⟩,path,all⟩
  · intro i
    by_cases hi : i.val < t
    · rw [path i hi,a.sides k hi]
      exact (ite_eq_left hi).symm
    rw [pair i (by omega),(order _).sides k (by change _ < 2; omega),atZero]
    dsimp [cellsSide]
    rw [ite_eq_right hi,pathSide,ite_eq_right (by omega)]
    simp only [directedEnd,Nat.mod_mod,t]
  · intro i j
    constructor
    · intro e
      rcases same (ConnectedComponent.sound e.reachable) with ⟨hi,hj⟩|⟨hi,hj,eq⟩
      · rw [path i hi,path j hj] at e
        exact .inl ⟨hi,hj,(a.adj k no hi hj).mp e⟩
      exact .inr ⟨hi,hj,eq,fun z ↦ e.ne (congrArg V (Fin.ext z))⟩
    rintro (⟨hi,hj,g⟩|⟨hi,hj,eq,ne⟩)
    · rw [path _ hi,path _ hj]
      exact (a.adj k no hi hj).mpr g
    rw [pair _ hi,pair _ hj]
    have u : (⟨(i.val - t) / 2,by have := i.isLt; omega⟩ : Fin n) =
        ⟨(j.val - t) / 2,by have := j.isLt; omega⟩ := Fin.ext eq
    rw [u]
    apply ((order _).adj k no (by change _ < 2; omega) (by change _ < 2; omega)).mpr
    change t ≤ i.val at hi
    change t ≤ j.val at hj
    change (i.val - t) / 2 = (j.val - t) / 2 at eq
    unfold pathAdj
    omega
  · intro i x e
    apply all
    rw [← ConnectedComponent.sound e.reachable]
    by_cases hi : i.val < t
    · exact .inl (by rw [path i hi,a.part hi])
    rw [pair i (by omega),inPair _ _ (by omega)]
    exact .inr ⟨_,rfl⟩
  intro i j g
  rcases same (congrArg (graph M b).connectedComponentMk g) with ⟨hi,hj⟩|⟨hi,hj,eq⟩
  · rw [path _ hi,path _ hj] at g
    exact Fin.ext (a.inj hi hj g)
  rw [pair _ hi,pair _ hj] at g
  have u : (⟨(i.val - t) / 2,by have := i.isLt; omega⟩ : Fin n) =
      ⟨(j.val - t) / 2,by have := j.isLt; omega⟩ := Fin.ext eq
  rw [u] at g
  have := (order _).inj (by change _ < 2; omega) (by change _ < 2; omega) g
  exact Fin.ext (by omega)

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
