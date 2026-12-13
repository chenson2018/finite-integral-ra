/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OneEndCover

/-!
# Finite families of rectangles with bounded common middles

The two families of outer sets cover an ordinary region at each end.
Every selected triple keeps all the finite extension properties in
`MiddleSets`. The hypothesis on separated partners is external.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X I : Type*} {M : code.Rep X} {b : ℕ}

theorem finiteEndSubcover (A : I → Set X)
    (cov : ∀ H, AtEnd M b H → ∃ i, A i ∈ H) :
    ∃ (F : Finset X) (U : Finset I), ∀ x, Extreme M F b x → ∃ i ∈ U, x ∈ A i := by
  classical
  by_contra! no
  let J := Finset X × Finset I
  choose x far miss using fun j : J ↦ no j.1 j.2
  let V := Ultrafilter.of (atTop : Filter J)
  have big (j : J) : ∀ᶠ l in V, j ≤ l :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  have hi : AtEnd M b (V.map x) :=
    fun F ↦ (big (F,∅)).mono fun j m p a ↦ far j p (m.1 a)
  obtain ⟨i,u⟩ := cov _ hi
  change ∀ᶠ j in V, x j ∈ A i at u
  obtain ⟨j,m,t⟩ := ((big (∅,{i})).and u).exists
  exact miss j i (m.2 (by simp)) t

theorem middleCover [Nonempty X] (k : Blue b)
    (left : ∀ H, AtEnd M b H → ∃ P : SeparatedPair M b, P.H = H)
    (right : ∀ L, AtEnd M (7 - b) L → ∃ P : SeparatedPair M b, P.L = L) :
    ∃ (F : Finset X) (U : Finset (SeparatedPair M b)) (A B C : ↥U → Set X),
      (∀ i, A i ∈ i.val.H ∧ B i ∈ i.val.L ∧ C i ∈ i.val.W ∧ MiddleSets M b (A i) (B i) (C i)) ∧
      (∀ x, Extreme M F b x → ∃ i, x ∈ A i) ∧
      (∀ y, Extreme M F (7 - b) y → ∃ i, y ∈ B i) := by
  classical
  choose A B C good using fun P : SeparatedPair M b ↦
    commonMiddles k P.hi P.lo P.left P.right P.mid
  obtain ⟨F,S,h⟩ := finiteEndSubcover (M := M) (b := b) A (by
    intro H hi
    obtain ⟨P,rfl⟩ := left H hi
    exact ⟨P,(good P).1⟩)
  obtain ⟨G,T,l⟩ := finiteEndSubcover (M := M) (b := 7 - b) B (by
    intro L lo
    obtain ⟨P,rfl⟩ := right L lo
    exact ⟨P,(good P).2.1⟩)
  refine ⟨F ∪ G,S ∪ T,fun i ↦ A i.val,fun i ↦ B i.val,fun i ↦ C i.val,
    fun i ↦ good i.val,?_,?_⟩
  · intro x e
    obtain ⟨i,m,a⟩ := h x fun p v ↦ e p (Finset.mem_union_left _ v)
    exact ⟨⟨i,Finset.mem_union_left _ m⟩,a⟩
  intro y e
  obtain ⟨i,m,a⟩ := l y fun p v ↦ e p (Finset.mem_union_right _ v)
  exact ⟨⟨i,Finset.mem_union_right _ m⟩,a⟩

end RACatalog.S0N2.RA79.PairSamples
