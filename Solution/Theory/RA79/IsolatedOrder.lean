/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathWithCells
public import Solution.Theory.RA79.PathProfiles
public import Solution.Theory.RA79.ParallelSix
public import Solution.Theory.RA79.IsolatedMarks

/-!
# Ordering the isolated components

Choose a separated pair in each component. Keep the first pair fixed,
and sort the remaining pairs by their record at that pair. In the
profile coordinates the high and low endpoints of pair i occupy
successive positions 2i and 2i+1.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph.Cell
open Deletion
variable {X : Type*} {M : code.Rep X} {b n : ℕ}

def hi (i : Fin n) : Fin (0 + false.toNat + 2 * n) :=
  ⟨2 * i.val,by change _ < 0 + 2 * n; omega⟩

def lo (i : Fin n) : Fin (0 + false.toNat + 2 * n) :=
  ⟨2 * i.val + 1,by change _ < 0 + 2 * n; omega⟩

private theorem halves (j : Fin (0 + false.toNat + 2 * n)) :
    ∃ i : Fin n, j = hi i ∨ j = lo i := by
  have u : j.val < 0 + 2 * n := j.isLt
  refine ⟨⟨j.val / 2,by omega⟩,?_⟩
  simp only [Fin.ext_iff,hi,lo]
  omega

private theorem layout (k : Blue b) (s : ∀ c : Part M b, Single c) (t : Fin n ≃ Cell M b) :
    ∃ (V : Fin (0 + false.toNat + 2 * n) → Node M b),
      PathWithCells 0 false n V b ∧ Function.Surjective V ∧
      (∀ i, V (hi i) = .inl (t i).high) ∧ ∀ i, V (lo i) = .inr (t i).low := by
  let idx (j : Fin (0 + false.toNat + 2 * n)) : Fin n :=
    ⟨j.val / 2,by have u : j.val < 0 + 2 * n := j.isLt; omega⟩
  let V (j : Fin (0 + false.toNat + 2 * n)) : Node M b :=
    if j.val % 2 = 0 then .inl (t (idx j)).high else .inr (t (idx j)).low
  have h (i : Fin n) : V (hi i) = .inl (t i).high := by
    have e : idx (hi i) = i := by apply Fin.ext; simp [idx,hi]
    simp [V,e,show (hi i).val % 2 = 0 by simp [hi]]
  have l (i : Fin n) : V (lo i) = .inr (t i).low := by
    have e : idx (lo i) = i := by apply Fin.ext; simp only [idx,lo]; omega
    simp [V,e,show (lo i).val % 2 ≠ 0 by simp only [lo]; omega]
  have all : Function.Surjective V := by
    rintro (u|v)
    · obtain ⟨w,e⟩ := has_neighbour k u
      obtain ⟨i,a⟩ := t.surjective ⟨u,w,isolated_of_single s e⟩
      exact ⟨hi i,by rw [h,a]⟩
    have e : ∃ u : Vertex M b, adj u v := by
      obtain ⟨u,e⟩ := has_neighbour (br k) v
      rcases k with rfl|rfl <;> exact ⟨u,e.flip⟩
    obtain ⟨u,e⟩ := e
    obtain ⟨i,a⟩ := t.surjective ⟨u,v,isolated_of_single s e⟩
    exact ⟨lo i,by rw [l,a]⟩
  have iff (i j : Fin n) : adj (t i).high (t j).low ↔ i = j :=
    ⟨fun a ↦ t.injective (high_injective ((t j).isolated.2.2 _ a)),
      by rintro rfl; exact (t i).isolated.1⟩
  refine ⟨V,⟨k,?_,?_,fun _ x _ ↦ all x,?_⟩,all,h,l⟩
  · intro i
    simp only [V,cellsSide,Bool.toNat_false,Nat.add_zero,not_lt_zero,ite_false,
      Nat.sub_zero,directedEnd]
    split <;> rfl
  · intro i j
    obtain ⟨i,rfl|rfl⟩ := halves i <;> obtain ⟨j,rfl|rfl⟩ := halves j <;>
      simp only [h,l,graph,iff,Fin.ext_iff] <;>
      simp only [cellsAdj,hi,lo,Bool.toNat_false,Nat.add_zero,Nat.sub_zero,false_iff] <;> omega
  intro i j
  obtain ⟨i,rfl|rfl⟩ := halves i <;> obtain ⟨j,rfl|rfl⟩ := halves j <;>
    simp only [h,l,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_implies]
  · exact fun e ↦ congrArg hi (t.injective (high_injective e))
  exact fun e ↦ congrArg lo (t.injective (low_injective e))

variable [Nonempty X]

noncomputable def edge (k : Blue b) (c : Cell M b) : ParallelSix.Edge M b :=
  let p := c.pick k
  ⟨p.H,p.L,p.W,p.sep⟩

theorem edge_apart (k : Blue b) {c u : Cell M b} (e : c ≠ u) :
    ParallelSix.Apart (edge k c) (edge k u) :=
  ⟨fun z ↦ apart e ⟨_,(c.pick k).high,_,(u.pick k).low,_,z.1,separate M _ _⟩,
    fun z ↦ apart e.symm ⟨_,(u.pick k).high,_,(c.pick k).low,_,z.1,separate M _ _⟩,
    (c.pick k).avoid_red (u.pick k) k e⟩

private theorem sort (k : Blue b) (t : Fin (n + 1) ≃ Cell M b) :
    ∃ u : Fin (n + 1) ≃ Cell M b, u 0 = t 0 ∧ ∀ i j, 0 < i → i < j →
      ParallelSix.key (edge k (u 0)) (edge k (u i)) <
        ParallelSix.key (edge k (u 0)) (edge k (u j)) := by
  let f := fun i : Fin n ↦ ParallelSix.key (edge k (t 0)) (edge k (t i.succ))
  let σ := Tuple.sort f
  let π : Fin (n + 1) → Fin (n + 1) := Fin.cases 0 (fun i ↦ (σ i).succ)
  have inj : Function.Injective π := by
    intro i j z
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [π,Fin.cases_zero,Fin.cases_succ] at z
    · rfl
    · exact (Fin.succ_ne_zero _ z.symm).elim
    · exact (Fin.succ_ne_zero _ z).elim
    exact congrArg Fin.succ (σ.injective (Fin.succ_inj.mp z))
  let u := (Equiv.ofBijective π (Finite.injective_iff_bijective.mp inj)).trans t
  refine ⟨u,rfl,?_⟩
  intro i j pos lt
  apply lt_of_le_of_ne
  · cases i using Fin.cases with
    | zero => exact (lt_irrefl _ pos).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) lt).elim
      | succ j => exact Tuple.monotone_sort f (Fin.succ_lt_succ_iff.mp lt).le
  exact ParallelSix.distinct k (edge_apart k (u.injective.ne pos.ne'))
    (edge_apart k (u.injective.ne (pos.trans lt).ne')) (edge_apart k (u.injective.ne lt.ne))

theorem order (k : Blue b) (s : ∀ c : Part M b, Single c) (t : Fin (n + 1) ≃ Cell M b) :
    ∃ (V : Fin (0 + false.toNat + 2 * (n + 1)) → Node M b) (E : Fin (n + 1) → ParallelSix.Edge M b),
      PathWithCells 0 false (n + 1) V b ∧ Function.Surjective V ∧
      (∀ i, represents (V (hi i)) (E i).H) ∧ (∀ i, represents (V (lo i)) (E i).L) ∧
      (∀ i j, i ≠ j → ParallelSix.Apart (E i) (E j)) ∧
      (∀ i j, 0 < i → i < j → ParallelSix.key (E 0) (E i) < ParallelSix.key (E 0) (E j)) ∧
      (∀ i d, Red d → Occurs (E i).H (V (lo i)) d) ∧
      (∀ i d, Red d → Occurs (E i).L (V (hi i)) d) := by
  obtain ⟨u,_,sorted⟩ := sort k t
  obtain ⟨V,a,all,h,l⟩ := layout k s u
  refine ⟨V,fun i ↦ edge k (u i),a,all,?_,?_,
    fun _ _ ne ↦ edge_apart k (u.injective.ne ne),sorted,?_,?_⟩
  · intro i
    rw [h]
    exact ((u i).pick k).high
  · intro i
    rw [l]
    exact ((u i).pick k).low
  · intro i d r
    rw [l]
    exact ((u i).isolated.generic_low k ((u i).pick k).high).mono fun _ v ↦ v.1 d r
  intro i d r
  rw [h]
  exact ((u i).isolated.generic_high k ((u i).pick k).low).mono fun _ v ↦ v.1 d r

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph.Cell
