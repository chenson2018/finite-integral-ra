/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LimitCells
public import Solution.Theory.RA79.LocalSplitters
import Mathlib.Data.Fintype.Pigeonhole

/-! # A red staircase requires infinitely many limits or a red half-graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {A : X → Prop}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : Set.Finite {B | Limit M B})

private theorem lateTest {x : ℕ → X} (h : From M A (· ∈ Set.range x))
    (n : ℕ) (E : Finset X) :
    ∃ i, n < i ∧ x i ∉ E ∧ ∀ t ∈ E, A t ↔ Red (M.L t (x i)) := by
  classical
  obtain ⟨_,o,⟨i,rfl⟩,e⟩ := h (E ∪ (Finset.range (n+1)).image x)
  refine ⟨i,?_,fun m ↦ o (Finset.mem_union_left _ m),fun t m ↦ e t (Finset.mem_union_left _ m)⟩
  by_contra! le
  exact o (Finset.mem_union_right _ (Finset.mem_image_of_mem x
    (Finset.mem_range.mpr (Nat.lt_succ_of_le le))))

include free fin in
private theorem lateCell {x : ℕ → X} (h : From M A (· ∈ Set.range x))
    (n : ℕ) (E : Finset X) :
    ∃ i, n < i ∧ Cell M A (x i) ∧ ∀ t ∈ E, A t ↔ Red (M.L t (x i)) := by
  classical
  obtain ⟨F,t⟩ := h.limit.cellTest free fin
  obtain ⟨i,lt,o,e⟩ := lateTest h n (F ∪ E)
  have out : x i ∉ F := fun m ↦ o (Finset.mem_union_left _ m)
  exact ⟨i,lt,t _ out (fun u m ↦ e u (Finset.mem_union_left _ m)),
    fun u m ↦ e u (Finset.mem_union_right _ m)⟩

include free fin in
/-- The completer of a suitably chosen off-diagonal edge must miss all
later points of the first chain, and one earlier point of the second.
The finite error sets of those two rows then force a contradiction. -/
theorem noStaircase (x y : ℕ → X) (d : ℕ) (s : Staircase M x y d) : False := by
  classical
  obtain ⟨A,a⟩ := fromInfinite M (D := (· ∈ Set.range x))
    (Set.infinite_range_of_injective (chainInjective M s.left))
  obtain ⟨B,b⟩ := fromInfinite M (D := (· ∈ Set.range y))
    (Set.infinite_range_of_injective (chainInjective M s.right))
  obtain ⟨l,_,hl,_⟩ := lateCell free fin b 0 ∅
  have el := hl.finiteErrors free
  obtain ⟨i,li,hi,p⟩ := lateCell free fin a l el.toFinset
  have ei := hi.finiteErrors free
  obtain ⟨j,ij,_,q⟩ := lateTest b i ei.toFinset
  obtain ⟨t,yt,tx⟩ := Deletion.complete s.red (s.earlier i j ij.le)
  have rt : Red (M.L t (x i)) := tx.symm ▸ s.red
  have out : ¬ A t := by
    obtain ⟨k,jk,_,e⟩ := lateTest a j {t}
    exact mt (e t (by simp)).mp (comparable M s.red yt (s.later k j jk))
  have mem : B t := (q t (ei.mem_toFinset.mpr
    (fun e ↦ out (e.mpr (reverseRed M rt))))).mpr (reverseRed M (yt.symm ▸ s.red))
  have miss := sameRed M rt (tx.trans (s.later i l li).symm)
  exact out ((p t (el.mem_toFinset.mpr
    (fun e ↦ miss (reverseRed M (e.mp mem))))).mpr rt)

include fin in
/-- An induced subdivision would distinguish any two original vertices
at infinitely many subdivision points. -/
theorem noSubdivision (x : ℕ → X) (t : ℕ → ℕ → X) (s : Subdivision M x t) : False := by
  obtain ⟨_,c,h⟩ := finiteSignedRows M fin
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (c ∘ x)
  let k (n : ℕ) := i+j+1+n
  have ik (n) : i < k n := by unfold k; omega
  have jk (n) : j < k n := by unfold k; omega
  have r (n) : Red (M.L (x (k n)) (t i (k n))) :=
    reverseRed M (.inl (s.path i _ (ik n)).2)
  have inj : Function.Injective (fun n ↦ t i (k n)) := by
    intro n m eq
    by_contra diff
    have d : k n ≠ k m := by unfold k; omega
    apply s.fresh i _ _ (ik m) (ik n).ne' d
    change t i (k n) = t i (k m) at eq
    exact eq ▸ r n
  apply (Set.infinite_range_of_injective inj)
  apply (h (x i) (x j) e).subset
  rintro _ ⟨n,rfl⟩
  have u : Red (M.L (x i) (t i (k n))) := .inl (s.path _ _ (ik n)).1
  exact ⟨u,fun eq ↦ s.fresh i _ j (ik n) ne.symm (jk n).ne (eq ▸ u)⟩

include free fin in
/-- Every infinite blue chain contains a reversed matching. Its second
chain avoids all common signed neighbours of the entire original chain. -/
theorem reversedOnChain {x : ℕ → X} (bx : BlueChain M x) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ t v a,
      ReversedMatching M (x ∘ g) t v a ∧ ∀ i, ClearOf M x (t i) := by
  obtain ⟨g,ig,h⟩ := bx.localPattern free
  refine ⟨g,ig,?_⟩
  rcases h with ⟨t,s,_⟩|⟨t,v,a,s,_⟩|m
  · exact (noSubdivision fin _ t s).elim
  · exact (noStaircase free fin _ _ a s.base).elim
  exact m

end RACatalog.S0N2.RA79.PageCover
