/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathLifting
public import Solution.Theory.RA79.PathTreeLine

/-!
# Lifting a longest path to any representatives

The first vertex determines which end plays the role of the high end.
The resulting path of probes inherits its endpoints' leaf conditions.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b n i : ℕ} {p : ℕ → Node M b}
  {x y : Node M b} {H L : Ultrafilter X}

def side : Node M b → ℕ
  | .inl _ => b
  | .inr _ => 7 - b

def represents (x : Node M b) (H : Ultrafilter X) :=
  match x with
  | .inl i => H ∈ probes i
  | .inr j => H ∈ probes j

theorem side_blue (k : Blue b) (x : Node M b) : Blue (side x) := by
  cases x
  · exact k
  exact br k

theorem opposite (k : Blue b) (e : (graph M b).Adj x y) : side y = 7 - side x := by
  cases x <;> cases y
  · exact False.elim e
  · rfl
  · exact (bd k).symm
  exact False.elim e

theorem represents.exists (x : Node M b) : ∃ H, represents x H := by
  cases x with
  | inl i | inr i => exact inhabited i

theorem represents.atEnd (a : represents x H) : AtEnd M (side x) H := by
  cases x <;> exact a.1

theorem represents.adjacency (a : represents x H) (c : represents y L) (k : Blue b)
    (ne : side x ≠ side y) : (graph M b).Adj x y ↔ JointRed M H L := by
  cases x <;> cases y
  · exact (ne rfl).elim
  · exact adj_iff k a c
  · exact (adj_iff k c a).trans ⟨JointRed.symm,JointRed.symm⟩
  exact (ne rfl).elim

theorem represents.leaf (a : represents x H) (k : Blue b) (t : IsLeaf x) : Leaf M (side x) H := by
  cases x with
  | inl j =>
    intro D u Q v
    exact congrArg Subtype.val (leafLeft.mp t (vertex u.1) (vertex v.1)
      ⟨H,a,D,mem_vertex u.1,u.2⟩ ⟨H,a,Q,mem_vertex v.1,v.2⟩)
  | inr j =>
    change Leaf M (7 - b) H
    intro D u Q v
    rcases k with rfl|rfl <;>
      exact congrArg Subtype.val (leafRight.mp t (vertex u.1) (vertex v.1)
        ⟨D,mem_vertex u.1,H,a,u.2.symm⟩ ⟨Q,mem_vertex v.1,H,a,v.2.symm⟩)

theorem Segment.parity (a : Segment p n) (k : Blue b) (h : i ≤ n) :
    side (p i) = directedEnd (side (p 0)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [opposite k (a.edge i h),ih (by omega)]
    have u := side_blue k (p 0)
    unfold Blue at u
    unfold directedEnd
    split_ifs <;> omega

theorem Segment.parity_ne (a : Segment p n) (k : Blue b)
    {j : ℕ} (s : i ≤ n) (t : j ≤ n) (ne : i % 2 ≠ j % 2) : side (p i) ≠ side (p j) := by
  rw [a.parity k s,a.parity k t]
  have u := side_blue k (p 0)
  unfold Blue at u
  unfold directedEnd
  split_ifs <;> omega

theorem Segment.lift (a : Segment p n) (k : Blue b) (no : ¬ HasSix M b)
    {q : ℕ → Ultrafilter X} (r : ∀ i ≤ n, represents (p i) (q i)) :
    ProbePath M (side (p 0)) (n + 1) q := by
  constructor
  · intro i s e
    have t := (r i (by omega)).atEnd
    rwa [a.parity k (by omega),directedEnd,ite_eq_left e] at t
  · intro i s e
    have t := (r i (by omega)).atEnd
    rwa [a.parity k (by omega),directedEnd,ite_eq_right (show i % 2 ≠ 0 by omega)] at t
  · intro i h
    exact ((r i (by omega)).adjacency (r (i + 1) (by omega)) k
      (a.parity_ne k (by omega) (by omega) (by omega))).mp (a.edge i (by omega))
  intro i j sep h e t
  have adj := ((r i (by omega)).adjacency (r j (by omega)) k
    (a.parity_ne k (by omega) (by omega) e)).mpr t
  have := a.adjacent k no (by omega) (by omega) adj
  omega

theorem Longest.lift (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b) :
    ∃ q : ℕ → Ultrafilter X, (∀ i, represents (p i) (q i)) ∧
      ProbePath M (side (p 0)) (n + 1) q ∧ Leaf M (side (p 0)) (q 0) ∧
      Leaf M (directedEnd (side (p 0)) n) (q n) := by
  choose q h using fun i ↦ represents.exists (p i)
  refine ⟨q,h,a.toSegment.lift k no (fun i _ ↦ h i),(h 0).leaf k (a.startLeaf k no),?_⟩
  rw [← a.parity k le_rfl]
  exact (h n).leaf k (a.endTip k no).2.1

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
