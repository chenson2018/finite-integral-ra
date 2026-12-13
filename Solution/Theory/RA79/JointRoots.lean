/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedRoot

/-! # Ordering the simultaneous roots and pulling finite patterns back -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Filter Deletion
universe u v
variable {X : Type u} {I : Type v} [LinearOrder I] {M : code.Rep X}

/-- A half-graph with a third blue chain of common roots. -/
structure JointRoots (M : code.Rep X) (p x y : I → X) (a b c d : ℕ) : Prop
    extends OrderedHalfGraph M x y a b c d where
  order : ∀ i j, i < j → M.L (p i) (p j) = 3
  anchors : ∀ i j, M.L (p i) (x j) = a ∧ M.L (y j) (p i) = a

theorem JointRoots.atRoot {p x y : I → X} {a b c d : ℕ} (o : JointRoots M p x y a b c d)
    (i : I) : OrderedRoot M (p i) x y a b c d := ⟨o.toOrderedHalfGraph,o.anchors i⟩

/-- Label 3 orders any finite independent set. Rank each element by the
number of its predecessors and enumerate in increasing rank. -/
theorem enumerateBlue {n : ℕ} (p : Fin n → X) (inj : Function.Injective p)
    (ind : ∀ i j, ¬ Red (M.L (p i) (p j))) :
    ∃ f : Fin n → Fin n, ∀ i j, i < j → M.L (p (f i)) (p (f j)) = 3 := by
  classical
  let S (j : Fin n) := Finset.univ.filter fun i ↦ M.L (p i) (p j) = 3
  have mem (i j) : i ∈ S j ↔ M.L (p i) (p j) = 3 := by simp [S]
  have out (i) : i ∉ S i := fun h ↦ by have t := (mem i i).mp h; rw [M.L_self] at t; omega
  have lt (i) : (S i).card < n := by
    simpa using Finset.card_lt_card (show S i ⊂ Finset.univ from
      ⟨Finset.subset_univ _,fun e ↦ out i (e (Finset.mem_univ _))⟩)
  let rank (i) : Fin n := ⟨_,lt i⟩
  have inc (i j) (h : M.L (p i) (p j) = 3) : rank i < rank j := by
    apply Finset.card_lt_card (s := S i) (t := S j)
    refine ⟨fun t e ↦ (mem _ _).mpr (step M (.inl rfl) ((mem _ _).mp e) h (ind t j)),
      fun e ↦ out i (e ((mem _ _).mpr h))⟩
  have total (i j) (h : i ≠ j) : M.L (p i) (p j) = 3 ∨ M.L (p j) (p i) = 3 := by
    have ne := mt (M.eq_zero_iff _ _).mp (mt (@inj i j) h)
    have a := ind i j
    have l : M.L (p i) (p j) < 5 := M.lt _ _
    unfold Red at a
    exact or_iff_not_imp_left.mpr fun e ↦ flip M (.inr rfl) (by omega)
  have mono : Function.Injective rank := by
    intro i j h
    by_contra ne
    rcases total i j ne with e|e
    · exact (inc i j e).ne h
    exact (inc j i e).ne h.symm
  choose f hf using Finite.surjective_of_injective mono
  refine ⟨f,fun i j h ↦ ?_⟩
  have e : rank (f i) < rank (f j) := by rwa [hf,hf]
  exact (total _ _ (fun a ↦ e.ne (congrArg rank a))).resolve_right
    fun t ↦ (inc _ _ t).not_ge e.le

theorem finiteJoint [Nonempty X] (M : code.Rep X) (n : ℕ) :
    ∃ (p x y : Fin n → X) (a b c d : ℕ), JointRoots M p x y a b c d := by
  classical
  obtain ⟨Y,R,_,_,_,copy,w,x,y,a,b,inj,h,g⟩ := forcedManyRoots M n
  obtain ⟨c,k,u⟩ := h.left
  obtain ⟨d,l,v⟩ := h.right
  have anchor (i j) : R.L (w i) (x j) = a ∧ R.L (y j) (w i) = a := by
    obtain ⟨f,t⟩ := cyc h.red (h.early j j le_rfl) (g i j).1 (g i j).2
    exact ⟨(rev (rr h.red) f).trans (rd h.red),t⟩
  obtain ⟨f,order⟩ := enumerateBlue (M := R) w inj
    (fun i j ↦ comparable R h.red (anchor i 0).2 (anchor j 0).2)
  let p := w ∘ f
  let s (i : Fin n) := x i
  let t (i : Fin n) := y i
  let F := Finset.univ.image p ∪ (Finset.univ.image s ∪ Finset.univ.image t)
  have P (i) : p i ∈ F := Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have S (i : Fin n) : x i ∈ F := Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ i)))
  have T (i : Fin n) : y i ∈ F := Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  obtain ⟨e,r⟩ := copy F
  exact ⟨e ∘ p,e ∘ s,e ∘ t,a,b,c,d,⟨h.red,h.blue,k,l,
    fun i j ij ↦ ⟨(r _ (S i) _ (S j)).trans (u _ _ ij),(r _ (T i) _ (T j)).trans (v _ _ ij)⟩,
    fun i j le ↦ (r _ (S i) _ (T j)).trans (h.early _ _ le),
    fun i j lt ↦ (r _ (S i) _ (T j)).trans (h.late _ _ lt)⟩,
    fun i j ij ↦ (r _ (P i) _ (P j)).trans (order i j ij),
    fun i j ↦ ⟨(r _ (P i) _ (S j)).trans (anchor (f i) j).1,
      (r _ (T j) _ (P i)).trans (anchor (f i) j).2⟩⟩

end RACatalog.S0N2.RA79
