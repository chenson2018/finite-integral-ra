/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndInternal

/-! # A coherent choice of signs on finite sets of ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M}
  (all : EndReflection M)

/-- The support can be sampled at one of the two blue ends. -/
def IsEnd (A : Vertex M) := ∃ b, Blue b ∧ A.EndAt b

theorem EndAt.isEnd {b : ℕ} (e : A.EndAt b) (k : Blue b) : A.IsEnd := ⟨b,k,e⟩

include all in
theorem Adj.endSymm (h : A.Adj B) (a : A.IsEnd) (b : B.IsEnd) : B.Adj A := by
  obtain ⟨_,k,e⟩ := a
  obtain ⟨_,l,f⟩ := b
  exact (EndLimit.symmetry f all l e k).mp h

theorem observeEnds (h : EndAgreement M) {S : Set (Vertex M)} (small : S.Finite)
    (ends : ∀ i ∈ S, IsEnd i) (A : Vertex M) : Forces M A.val (Observes S A) := by
  classical
  let := small.fintype
  have test (j : ↥S) : Forces M A.val (fun x ↦ j.val.val x ↔ A.Adj j.val) := by
    obtain ⟨_,k,e⟩ := ends j j.property
    exact EndLimit.testOrdinary e h k A.property
  choose F t using test
  refine ⟨Finset.univ.biUnion F,fun x o u J m ↦ ?_⟩
  let j : ↥S := ⟨J,m⟩
  have sub : F j ⊆ Finset.univ.biUnion F := fun _ n ↦ Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,n⟩
  exact t j x (fun n ↦ o (sub n)) (fun y n ↦ u y (sub n))

include all in
theorem sampleEnds {S : Set (Vertex M)} (small : S.Finite)
    (ends : ∀ i ∈ S, IsEnd i) (A : Vertex M) (a : A.IsEnd) :
    From M A.val (Observes S A) := by
  classical
  let := small.fintype
  obtain ⟨b,r,d⟩ := a
  have test (j : ↥S) : EndForces M A.val (fun x ↦ j.val.val x ↔ j.val.Adj A) b := by
    obtain ⟨_,k,e⟩ := ends j j.property
    exact all.testEnds r A.val k e
  choose F t using test
  suffices f : EndForces M A.val (Observes S A) b from (f.sample d).fromSupport
  refine ⟨Finset.univ.biUnion F,fun x o u J m ↦ ?_⟩
  let j : ↥S := ⟨J,m⟩
  have sub : F j ⊆ Finset.univ.biUnion F := fun _ n ↦ Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,n⟩
  have e := t j x (fun n ↦ o (sub n)) (fun y n ↦ u y (sub n))
  exact e.trans ⟨fun h ↦ Adj.endSymm all h (ends J m) (d.isEnd r),
    fun h ↦ Adj.endSymm all h (d.isEnd r) (ends J m)⟩

include all in
private theorem partialEndSelection [Nonempty X] (S : Finset (Vertex M)) (E : Finset X)
    (ends : ∀ i ∈ S, IsEnd i) (T : Finset (Vertex M)) (sub : T ⊆ S) :
    ∃ f : Vertex M → X, (∀ i ∈ T, Observes S i (f i) ∧ f i ∉ E) ∧
      ∀ i ∈ T, ∀ j ∈ T, i.Adj j ↔ Red (M.L (f i) (f j)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary _,by simp⟩
  | @insert i T out ih =>
    obtain ⟨f,c,e⟩ := ih (Finset.subset_insert _ _ |>.trans sub)
    obtain ⟨x,o,cx,t⟩ :=
      sampleEnds all S.finite_toSet ends i (ends i (sub (by simp))) (E ∪ T.image f)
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
      exact iff_of_false (noSelf k) (by unfold Red; omega)
    · rw [gi,eq k n]
      have a := ends j (sub (by simp))
      have b := ends k (sub (Finset.mem_insert_of_mem n))
      exact ⟨fun h ↦ reverseRed M ((side k n).mp (h.endSymm all a b)),
        fun h ↦ ((side k n).mpr (reverseRed M h)).endSymm all b a⟩
    · rw [gi,eq j mj]
      exact side j mj
    rw [eq j mj,eq k n]
    exact e j mj k n

/-- Labels on ends agree with ordinary representatives on each finite
set of ends. The labels outside the ends are unconstrained. -/
structure EndDiagram (M : code.Rep X) where
  label : Vertex M → Vertex M → ℕ
  red : ∀ {i j}, IsEnd i → IsEnd j → (i.Adj j ↔ Red (label i j))
  sample : ∀ S : Finset (Vertex M), (∀ i ∈ S, IsEnd i) → ∃ f : Vertex M → X,
    (∀ i ∈ S, Observes S i (f i)) ∧
    (∀ i ∈ S, ∀ j ∈ S, External M j.val (f i)) ∧
    ∀ i ∈ S, ∀ j ∈ S, M.L (f i) (f j) = label i j

include all in
theorem endDiagram (A : Vertex M) : Nonempty (EndDiagram M) := by
  classical
  obtain ⟨x,_⟩ := A.property ∅
  let : Nonempty X := ⟨x⟩
  let E (i : Vertex M) := i.property.finiteExceptions.toFinset
  let T (S : Finset (Vertex M)) := S.filter IsEnd
  have mem {S : Finset (Vertex M)} {i : Vertex M} (h : i ∈ S) (a : i.IsEnd) :
      i ∈ T S := Finset.mem_filter.mpr ⟨h,a⟩
  choose f cell red using fun S : Finset (Vertex M) ↦
    partialEndSelection all (T S) (S.biUnion E) (fun _ m ↦ (Finset.mem_filter.mp m).2)
      (T S) (Finset.Subset.refl _)
  let U := Ultrafilter.of (atTop : Filter (Finset (Vertex M)))
  let l (i j : Vertex M) S : Fin 5 := ⟨M.L (f S i) (f S j),M.lt _ _⟩
  have pick (i j) : ∃ d : Fin 5, ∀ᶠ S in (U : Filter _), l i j S = d :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun S ↦ ⟨l i j S,rfl⟩)
  choose c eq using pick
  have large (S : Finset (Vertex M)) : ∀ᶠ T in (U : Filter _), S ⊆ T :=
    (eventually_ge_atTop S).filter_mono (Ultrafilter.of_le _)
  refine ⟨fun i j ↦ (c i j).val,fun {i j} a b ↦ ?_,fun S ends ↦ ?_⟩
  · obtain ⟨T,h,e⟩ := ((large {i,j}).and (eq i j)).exists
    rw [← e]
    exact red T i (mem (h (by simp)) a) j (mem (h (by simp)) b)
  have good : ∀ᶠ T in (U : Filter _), ∀ i ∈ S, ∀ j ∈ S, l i j T = c i j :=
    (eventually_all_finset S).mpr fun i _ ↦ (eventually_all_finset S).mpr fun j _ ↦ eq i j
  obtain ⟨T,h,e⟩ := ((large S).and good).exists
  refine ⟨f T,fun i m j n ↦ (cell T i (mem (h m) (ends _ m))).1 j (mem (h n) (ends _ n)),
    fun i m j n ↦ ?_,
    fun i m j n ↦ congrArg Fin.val (e i m j n)⟩
  by_contra bad
  exact (cell T i (mem (h m) (ends _ m))).2 (Finset.mem_biUnion.mpr
    ⟨j,h n,j.property.finiteExceptions.mem_toFinset.mpr bad⟩)

namespace EndDiagram
variable (G : EndDiagram M)

def arrow (i j : Vertex M) := G.label i j = 1

theorem cycSign (a : A.IsEnd) (b : B.IsEnd) (c : C.IsEnd)
    (u : A.Adj B) (v : A.Adj C) (e : B.Adj C) :
    G.arrow A B ↔ ¬ G.arrow A C := by
  classical
  obtain ⟨f,_,_,h⟩ := G.sample {A,B,C} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]; rintro i (rfl|rfl|rfl) <;> assumption)
  have r := (G.red a b).mp u
  have s := (G.red a c).mp v
  have q := (G.red b c).mp e
  unfold arrow
  rw [← h A (by simp) B (by simp)] at r ⊢
  rw [← h A (by simp) C (by simp)] at s ⊢
  rw [← h B (by simp) C (by simp)] at q
  have t := (cyc r rfl s q).1
  unfold Red at r
  omega

theorem reverse (a : A.IsEnd) (b : B.IsEnd) (u : A.Adj B) : G.arrow A B ↔ ¬ G.arrow B A := by
  classical
  obtain ⟨f,_,_,h⟩ := G.sample {A,B} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]; rintro i (rfl|rfl) <;> assumption)
  have r := (G.red a b).mp u
  unfold arrow
  rw [← h A (by simp) B (by simp)] at r ⊢
  rw [← h B (by simp) A (by simp)]
  have t := rev r rfl
  unfold Red at r
  omega

/-- Red triangles of ends are cyclic with the same label on all three steps. -/
theorem triangle (a : A.IsEnd) (b : B.IsEnd) (c : C.IsEnd)
    (u : A.Adj B) (v : A.Adj C) (e : B.Adj C) :
    G.label B C = G.label A B ∧ G.label C A = G.label A B := by
  classical
  obtain ⟨f,_,_,h⟩ := G.sample {A,B,C} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]; rintro i (rfl|rfl|rfl) <;> assumption)
  have r := (G.red a b).mp u
  have s := (G.red a c).mp v
  have q := (G.red b c).mp e
  rw [← h A (by simp) B (by simp)] at r ⊢
  rw [← h A (by simp) C (by simp)] at s
  rw [← h B (by simp) C (by simp)] at q ⊢
  rw [← h C (by simp) A (by simp)]
  obtain ⟨t,w⟩ := cyc r rfl s q
  exact ⟨w,(rev (rr r) t).trans (rd r)⟩

end EndDiagram
end RACatalog.S0N2.RA79.PageCover.Vertex
