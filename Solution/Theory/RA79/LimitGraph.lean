/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndLink

/-! # A finite induced graph on the limiting red neighbourhoods -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion

abbrev Vertex {X : Type*} (M : code.Rep X) := {A : X → Prop // Limit M A}

namespace Vertex
variable {X : Type*} {M : code.Rep X} {A B C D : Vertex M}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : Set.Finite {P | Limit M P})

def Adj (A B : Vertex M) := From M A.val B.val
def EndAt (A : Vertex M) (b : ℕ) := EndLimit M A.val b

include free in
theorem Adj.symm (a : A.Adj B) : B.Adj A := (contact free A.property B.property).mp a

include free fin in
theorem loopless (A : Vertex M) : ¬ A.Adj A := noCellLoop free fin A.property

/-- A finite selection of points, one per specified limit, preserving
the whole induced red graph. The cells themselves need not be distinct. -/
def Selection (S : Finset (Vertex M)) (f : Vertex M → X) :=
  (∀ i ∈ S, Cell M i.val (f i)) ∧ (∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) ∧
    ∀ i ∈ S, ∀ j ∈ S, i.Adj j ↔ Red (M.L (f i) (f j))

include free fin in
theorem selectOn [Nonempty X] (S : Finset (Vertex M)) (E : Finset X) :
    ∃ f, Selection S f ∧ ∀ i ∈ S, f i ∉ E := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨fun _ ↦ x,by simp [Selection]⟩
  | @insert i S out ih =>
    obtain ⟨f,⟨c,inj,e⟩,avoid⟩ := ih
    obtain ⟨x,o,cx,t⟩ := (i.property.cellTest free fin).fromLimit i.property (E ∪ S.image f)
    let g := Function.update f i x
    have gi : g i = x := Function.update_self _ _ _
    have eq (j) (m : j ∈ S) : g j = f j :=
      Function.update_of_ne (show j ≠ i from fun h ↦ out (h ▸ m)) _ _
    have ne (j) (m : j ∈ S) : x ≠ f j := fun h ↦
      o (Finset.mem_union_right _ (h.symm ▸ Finset.mem_image_of_mem f m))
    have side (j) (m : j ∈ S) : j.Adj i ↔ Red (M.L (f j) x) :=
      ((c _ m).2 _ i.property).symm.trans
        (t _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f m)))
    refine ⟨g,⟨?_,?_,?_⟩,?_⟩
    · intro j m
      rcases Finset.mem_insert.mp m with rfl|m
      · rwa [gi]
      rw [eq j m]
      exact c _ m
    · intro j m k n
      rcases Finset.mem_insert.mp m with rfl|mj <;> rcases Finset.mem_insert.mp n with rfl|n
      · simp
      · rw [gi,eq k n]; exact fun h ↦ (ne k n h).elim
      · rw [gi,eq j mj]; exact fun h ↦ (ne j mj h.symm).elim
      rw [eq j mj,eq k n]
      exact inj j mj k n
    · intro j m k n
      rcases Finset.mem_insert.mp m with rfl|mj <;> rcases Finset.mem_insert.mp n with rfl|n
      · rw [M.L_self]
        exact iff_of_false (loopless free fin _) (by unfold Red; omega)
      · rw [gi,eq k n]
        exact ⟨fun h ↦ reverseRed M ((side k n).mp (h.symm free)),
          fun h ↦ ((side k n).mpr (reverseRed M h)).symm free⟩
      · rw [gi,eq j mj]
        exact side j mj
      rw [eq j mj,eq k n]
      exact e j mj k n
    intro j m
    rcases Finset.mem_insert.mp m with rfl|m
    · rw [gi]; exact fun h ↦ o (Finset.mem_union_left _ h)
    rw [eq j m]
    exact avoid _ m

include free fin in
theorem selection [Nonempty X] (E : Finset X) :
    ∃ f : Vertex M → X, Function.Injective f ∧ (∀ i, Cell M i.val (f i) ∧ f i ∉ E) ∧
      ∀ i j, i.Adj j ↔ Red (M.L (f i) (f j)) := by
  let := fin.fintype
  obtain ⟨f,⟨c,inj,e⟩,o⟩ := selectOn free fin (Finset.univ : Finset (Vertex M)) E
  exact ⟨f,fun _ _ ↦ inj _ (Finset.mem_univ _) _ (Finset.mem_univ _),
    fun i ↦ ⟨c i (Finset.mem_univ _),o i (Finset.mem_univ _)⟩,
    fun _ _ ↦ e _ (Finset.mem_univ _) _ (Finset.mem_univ _)⟩

include free fin in
/-- Every neighbourhood in the graph is bipartite. -/
theorem link (A : Vertex M) :
    ∃ P : Vertex M → Prop, ∀ i j, A.Adj i → A.Adj j → i.Adj j → (P i ↔ ¬ P j) := by
  obtain ⟨x,_⟩ := A.property ∅
  let : Nonempty X := ⟨x⟩
  obtain ⟨f,_,_,e⟩ := selection free fin ∅
  refine ⟨fun i ↦ M.L (f A) (f i) = 1,fun i j a b c ↦ ?_⟩
  have r := (e _ _).mp a
  have t := (cyc r rfl ((e _ _).mp b) ((e _ _).mp c)).1
  unfold Red at r
  omega

/-- A directed comparison is required on every blue pair between cells. -/
def Below (A B : Vertex M) :=
  ∀ x y, Cell M A.val x → Cell M B.val y → M.L y x ≠ 3

theorem OrderedEnds.below {U V : Vertex M}
    (o : OrderedEnds M A.val B.val C.val)
    (bu : ¬ U.Adj B) (cu : ¬ U.Adj C) (av : ¬ V.Adj A) (cv : ¬ V.Adj C) : U.Below V :=
  fun x y h k ↦ o x y (mt (h.2 _ B.property).mp bu) (mt (h.2 _ C.property).mp cu)
    (mt (k.2 _ A.property).mp av) (mt (k.2 _ C.property).mp cv)

include free fin in
theorem Below.opposite (u : A.Below B) (v : B.Below A) : A.Adj B := by
  by_contra n
  obtain ⟨x,_,h,_⟩ := (A.property.cellTest free fin).fromLimit A.property ∅
  obtain ⟨y,o,k,e⟩ := (B.property.cellTest free fin).fromLimit B.property {x}
  have nr := mt (e x (by simp)).mpr (mt (h.2 _ B.property).mp n)
  have z := mt (M.eq_zero_iff x y).mp
    (show x ≠ y from fun eq ↦ o (eq ▸ Finset.mem_singleton_self x))
  have lt : M.L x y < 5 := M.lt _ _
  have s := v y x k h
  apply u x y h k
  apply flip M (b := 4) (.inr rfl)
  unfold Red at nr
  omega

end Vertex
end RACatalog.S0N2.RA79.PageCover
