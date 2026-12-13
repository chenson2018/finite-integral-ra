/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathTree
public import Solution.Theory.RA79.PathOrientationEnd

/-!
# Longest paths in the crossing graph

The index n counts edges. The entries of p beyond n are unused.
Replacing the first endpoint by another neighbour of the second
vertex gives a path of the same length, so that neighbour must
also be a leaf. Reduction then forces the two endpoints to agree.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b n i j : ℕ} {p : ℕ → Node M b} {y : Node M b}

structure Segment (p : ℕ → Node M b) (n : ℕ) : Prop where
  distinct : Set.InjOn p (Set.Iic n)
  edge : ∀ i, i < n → (graph M b).Adj (p i) (p (i + 1))

structure Longest (p : ℕ → Node M b) (n : ℕ) : Prop extends Segment p n where
  maximal : ∀ {q m}, Segment q m → (graph M b).Reachable (p 0) (q 0) → m ≤ n

theorem Segment.reach (a : Segment p n) (h : i ≤ n) :
    (graph M b).Reachable (p 0) (p i) := by
  induction i with
  | zero => exact .rfl
  | succ i ih => exact (ih (by omega)).trans (a.edge i h).reachable

theorem Segment.ne (a : Segment p n) (u : i ≤ n) (v : j ≤ n) (e : i ≠ j) :
    p i ≠ p j := fun h ↦ e (a.distinct u v h)

theorem Segment.bound [Finite (Node M b)] (a : Segment p n) : n < Nat.card (Node M b) := by
  let f (i : Fin (n + 1)) := p i.val
  have inj : Function.Injective f := fun i j e ↦ Fin.ext (a.distinct
    (show i.val ≤ n by omega) (show j.val ≤ n by omega) e)
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin] at h
  exact h

theorem longest_exists (k : Blue b) (x : Node M b) :
    ∃ n p, Longest p n ∧ (graph M b).Reachable x (p 0) := by
  classical
  have : Nonempty X := by
    cases x with
    | inl v | inr v =>
      obtain ⟨H,_⟩ := inhabited v
      exact ⟨(read M H H).exists.choose⟩
  have := node_finite M k
  let good (n : ℕ) := ∃ p, Segment p n ∧ (graph M b).Reachable x (p 0)
  have zero : good 0 := by
    refine ⟨fun _ ↦ x,⟨?_,by simp⟩,.rfl⟩
    intro i hi j hj _
    simp only [Set.mem_Iic] at hi hj
    omega
  obtain ⟨p,a,r⟩ := Nat.findGreatest_spec (Nat.zero_le (Nat.card (Node M b))) zero
  refine ⟨_,p,⟨a,?_⟩,r⟩
  intro q m t u
  exact Nat.le_findGreatest t.bound.le (show good m from ⟨q,t,r.trans u⟩)

theorem Segment.adjacent (a : Segment p n) (k : Blue b) (no : ¬ HasSix M b)
    (u : i ≤ n) (v : j ≤ n) (e : (graph M b).Adj (p i) (p j)) :
    i + 1 = j ∨ j + 1 = i := by
  have gap (s t : ℕ) (g : s + 1 < t) (small : t ≤ n)
      (edge : (graph M b).Adj (p s) (p t)) : False := by
    apply noRing k no (p := fun x ↦ p (s + x)) (n := t - s + 1)
    refine ⟨by omega,?_,fun x h ↦ a.edge (s + x) (by omega),?_⟩
    · intro x hx y hy eq
      simp only [Set.mem_Iio] at hx hy
      exact Nat.add_left_cancel (a.distinct (x₁ := s + x) (x₂ := s + y)
        (show s + x ≤ n by omega) (show s + y ≤ n by omega) eq)
    rw [show s + (t - s + 1 - 1) = t by omega,Nat.add_zero]
    exact edge.symm
  have ne : i ≠ j := fun t ↦ e.ne (congrArg p t)
  have l : ¬ i + 1 < j := fun g ↦ gap i j g v e
  have r : ¬ j + 1 < i := fun g ↦ gap j i g u e.symm
  omega

theorem Longest.reverse (a : Longest p n) : Longest (fun i ↦ p (n - i)) n := by
  refine ⟨⟨?_,?_⟩,fun t u ↦ a.maximal t ((a.reach (show n - 0 ≤ n by omega)).trans u)⟩
  · intro i hi j hj e
    simp only [Set.mem_Iic] at hi hj
    have := a.distinct (x₁ := n - i) (x₂ := n - j)
      (show n - i ≤ n by omega) (show n - j ≤ n by omega) e
    omega
  intro i h
  have e := (a.edge (n - (i + 1)) (by omega)).symm
  rwa [show n - (i + 1) + 1 = n - i by omega] at e

theorem Longest.firstNeighbour (a : Longest p n)
    (e : (graph M b).Adj (p 0) y) : ∃ i ≤ n, y = p i := by
  by_contra! bad
  let q : ℕ → Node M b := fun i ↦ if i = 0 then y else p (i - 1)
  have t : Segment q (n + 1) := by
    constructor
    · intro i hi j hj h
      simp only [Set.mem_Iic] at hi hj
      cases i <;> cases j <;>
        simp only [q,ite_true,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one] at h
      · rfl
      · exact (bad _ (by omega) h).elim
      · exact (bad _ (by omega) h.symm).elim
      exact congrArg Nat.succ (a.distinct (by simp; omega) (by simp; omega) h)
    intro i hi
    cases i with
    | zero => exact e.symm
    | succ i => simpa [q] using a.edge i (by omega)
  exact Nat.not_succ_le_self _ (a.maximal t e.reachable)

theorem Longest.positive (a : Longest p n) (k : Blue b) : 0 < n := by
  obtain ⟨y,e⟩ := node_has_neighbour k (p 0)
  obtain ⟨i,t,rfl⟩ := a.firstNeighbour e
  have : 0 ≠ i := fun f ↦ e.ne (congrArg p f)
  omega

theorem Longest.firstOnly (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (e : (graph M b).Adj (p 0) y) : y = p 1 := by
  obtain ⟨i,t,rfl⟩ := a.firstNeighbour e
  have := a.adjacent k no (Nat.zero_le n) t e
  rw [show i = 1 by omega]

theorem Longest.startLeaf (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b) :
    IsLeaf (p 0) :=
  fun _ _ e f ↦ (a.firstOnly k no e).trans (a.firstOnly k no f).symm

theorem Longest.replace (a : Longest p n) (pos : 0 < n) (e : (graph M b).Adj (p 1) y)
    (fresh : ∀ i ≤ n, y ≠ p i) : Longest (fun i ↦ if i = 0 then y else p i) n := by
  refine ⟨⟨?_,?_⟩,fun t u ↦ a.maximal t (((a.edge 0 pos).reachable.trans e.reachable).trans u)⟩
  · intro i hi j hj eq
    change (if i = 0 then y else p i) = (if j = 0 then y else p j) at eq
    split_ifs at eq with h g
    · exact h.trans g.symm
    · exact (fresh j hj eq).elim
    · exact (fresh i hi eq.symm).elim
    exact a.distinct hi hj eq
  intro i h
  cases i with
  | zero => exact e.symm
  | succ i => exact a.edge _ h

theorem Longest.secondOnly (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (e : (graph M b).Adj (p 1) y) (ne : y ≠ p 0) : y = p 2 := by
  have h := a.positive k
  by_cases t : ∃ i ≤ n, y = p i
  · obtain ⟨i,u,rfl⟩ := t
    have := a.adjacent k no h u e
    rcases this with f|f
    · rw [← f]
    exact (ne (congrArg p (by omega))).elim
  push Not at t
  have leaf : IsLeaf y := (a.replace h e t).startLeaf k no
  exact (ne (leaf_unique k e (a.edge 0 h).symm leaf (a.startLeaf k no))).elim

theorem Longest.startTip (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b) :
    Tip (p 0) (p 1) :=
  ⟨a.edge 0 (a.positive k),a.startLeaf k no,fun _ _ e f u v ↦
    (a.secondOnly k no e u).trans (a.secondOnly k no f v).symm⟩

theorem Longest.endTip (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b) :
    Tip (p n) (p (n - 1)) := by
  simpa only [Nat.sub_zero] using a.reverse.startTip k no

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
