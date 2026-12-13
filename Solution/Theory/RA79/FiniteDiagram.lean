/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndSetup

/-! # A coherent choice of signs on all finite sets of limits -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d)

include free in
private theorem partialSelection [Nonempty X] (S : Finset (Vertex M)) (E : Finset X)
    (T : Finset (Vertex M)) (sub : T ⊆ S) :
    ∃ f : Vertex M → X, (∀ i ∈ T, Observes S i (f i) ∧ f i ∉ E) ∧
      ∀ i ∈ T, ∀ j ∈ T, i.Adj j ↔ Red (M.L (f i) (f j)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary _,by simp⟩
  | @insert i T out ih =>
    obtain ⟨f,c,e⟩ := ih (Finset.subset_insert _ _ |>.trans sub)
    obtain ⟨x,o,cx,t⟩ := (observe free S.finite_toSet i).fromLimit i.property (E ∪ T.image f)
    let g := Function.update f i x
    have gi : g i = x := Function.update_self _ _ _
    have eq (j) (m : j ∈ T) : g j = f j :=
      Function.update_of_ne (show j ≠ i from fun h ↦ out (h ▸ m)) _ _
    have side (j) (m : j ∈ T) : j.Adj i ↔ Red (M.L (f j) x) :=
      ((c _ m).1 i (sub (Finset.mem_insert_self _ _))).symm.trans
        (t _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f m)))
    refine ⟨g,?_,?_⟩
    · intro j m
      rcases Finset.mem_insert.mp m with rfl|m
      · rw [gi]
        exact ⟨cx,fun h ↦ o (Finset.mem_union_left _ h)⟩
      rw [eq j m]
      exact c _ m
    intro j m k n
    rcases Finset.mem_insert.mp m with rfl|mj <;> rcases Finset.mem_insert.mp n with rfl|n
    · rw [M.L_self]
      exact iff_of_false (k.property.noLoop free) (by unfold Red; omega)
    · rw [gi,eq k n]
      exact ⟨fun h ↦ reverseRed M ((side k n).mp (h.symm free)),
        fun h ↦ ((side k n).mpr (reverseRed M h)).symm free⟩
    · rw [gi,eq j mj]
      exact side j mj
    rw [eq j mj,eq k n]
    exact e j mj k n

include free in
theorem irreflexive (A : Vertex M) : ¬ A.Adj A := A.property.noLoop free

/-- Signs are chosen coherently, but ordinary representatives are only
needed on finite sets, which can include arbitrary extra tests. -/
structure Diagram (M : code.Rep X) where
  label : Vertex M → Vertex M → ℕ
  red : ∀ i j, i.Adj j ↔ Red (label i j)
  sample : ∀ S : Finset (Vertex M), ∃ f : Vertex M → X,
    (∀ i ∈ S, Observes S i (f i)) ∧
    (∀ i ∈ S, ∀ j ∈ S, External M j.val (f i)) ∧
    ∀ i ∈ S, ∀ j ∈ S, M.L (f i) (f j) = label i j

include free in
theorem diagram (A : Vertex M) : Nonempty (Diagram M) := by
  classical
  obtain ⟨x,_⟩ := A.property ∅
  let : Nonempty X := ⟨x⟩
  let E (i : Vertex M) := i.property.finiteExceptions.toFinset
  choose f cell red using fun S : Finset (Vertex M) ↦
    partialSelection free S (S.biUnion E) S (Finset.Subset.refl S)
  let U := Ultrafilter.of (atTop : Filter (Finset (Vertex M)))
  let l (i j : Vertex M) S : Fin 5 := ⟨M.L (f S i) (f S j),M.lt _ _⟩
  have pick (i j) : ∃ d : Fin 5, ∀ᶠ S in (U : Filter _), l i j S = d :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun S ↦ ⟨l i j S,rfl⟩)
  choose c eq using pick
  have large (S : Finset (Vertex M)) : ∀ᶠ T in (U : Filter _), S ⊆ T :=
    (eventually_ge_atTop S).filter_mono (Ultrafilter.of_le _)
  refine ⟨fun i j ↦ (c i j).val,fun i j ↦ ?_,fun S ↦ ?_⟩
  · obtain ⟨T,h,e⟩ := ((large {i,j}).and (eq i j)).exists
    rw [← e]
    exact red T i (h (by simp)) j (h (by simp))
  have good : ∀ᶠ T in (U : Filter _), ∀ i ∈ S, ∀ j ∈ S, l i j T = c i j :=
    (eventually_all_finset S).mpr fun i _ ↦ (eventually_all_finset S).mpr fun j _ ↦ eq i j
  obtain ⟨T,h,e⟩ := ((large S).and good).exists
  refine ⟨f T,fun i m j n ↦ (cell T i (h m)).1 j (h n),fun i m j n ↦ ?_,
    fun i m j n ↦ congrArg Fin.val (e i m j n)⟩
  by_contra bad
  exact (cell T i (h m)).2 (Finset.mem_biUnion.mpr
    ⟨j,h n,j.property.finiteExceptions.mem_toFinset.mpr bad⟩)

namespace Diagram
variable (G : Diagram M)

def arrow (i j : Vertex M) := G.label i j = 1

theorem cycSign (u : A.Adj B) (v : A.Adj C) (e : B.Adj C) :
    G.arrow A B ↔ ¬ G.arrow A C := by
  classical
  obtain ⟨f,_,_,h⟩ := G.sample {A,B,C}
  have r := (G.red _ _).mp u
  have s := (G.red _ _).mp v
  have q := (G.red _ _).mp e
  unfold arrow
  rw [← h A (by simp) B (by simp)] at r ⊢
  rw [← h A (by simp) C (by simp)] at s ⊢
  rw [← h B (by simp) C (by simp)] at q
  have t := (cyc r rfl s q).1
  unfold Red at r
  omega

theorem reverse (u : A.Adj B) : G.arrow A B ↔ ¬ G.arrow B A := by
  classical
  obtain ⟨f,_,_,h⟩ := G.sample {A,B}
  have r := (G.red _ _).mp u
  unfold arrow
  rw [← h A (by simp) B (by simp)] at r ⊢
  rw [← h B (by simp) A (by simp)]
  have t := rev r rfl
  unfold Red at r
  omega

end Diagram
end RACatalog.S0N2.RA79.PageCover.Vertex
