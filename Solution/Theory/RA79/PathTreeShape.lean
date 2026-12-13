/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathTreeLine

/-!
# A component is a longest path with extra leaves

The path has one edge or at least four. Every vertex outside it
has a unique neighbour on it. These extra leaves attach at internal
indices from 3 through n − 3, at most one per index and never at
two consecutive indices.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b n i j : ℕ} {p : ℕ → Node M b} {y z : Node M b}

namespace Longest

theorem lengths (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b) : n = 1 ∨ 4 ≤ n := by
  have pos := a.positive k
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  rcases cases with h|rfl|rfl|h
  · exact .inl h
  · exact (a.ne (i := 0) (j := 2) (by decide) le_rfl (by decide) (leaf_unique k
      (a.edge 0 pos).symm (a.edge 1 (by decide)) (a.startLeaf k no) (a.endTip k no).2.1)).elim
  · exact (leaf_three k (a.edge 0 pos) (a.edge 1 (by decide)) (a.edge 2 (by decide))
      (a.startLeaf k no) (a.endTip k no).2.1
      (a.ne (by decide) (by decide) (by decide)) (a.ne (by decide) le_rfl (by decide))).elim
  exact .inr h

def Extra (p : ℕ → Node M b) (n i : ℕ) (y : Node M b) :=
  i ≤ n ∧ (graph M b).Adj (p i) y ∧ ∀ j ≤ n, y ≠ p j

theorem Extra.reverse (e : Extra p n i y) : Extra (fun j ↦ p (n - j)) n (n - i) y :=
  ⟨by omega,by dsimp; rw [show n - (n - i) = i by have := e.1; omega]; exact e.2.1,
    fun j _ ↦ e.2.2 _ (by omega)⟩

theorem lower (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (e : Extra p n i y) : 2 ≤ i := by
  have pos := a.positive k
  rcases a.lengths k no with h|h
  · have u : i = 0 ∨ i = 1 := by have := e.1; omega
    rcases u with rfl|rfl
    · exact (e.2.2 1 pos (a.firstOnly k no e.2.1)).elim
    exact (e.2.2 0 (Nat.zero_le _) ((a.endTip k no).2.1 y (p 0)
      (by rw [h]; exact e.2.1) (by rw [h]; exact (a.edge 0 pos).symm))).elim
  by_contra t
  have u : i = 0 ∨ i = 1 := by omega
  rcases u with rfl|rfl
  · exact e.2.2 1 pos (a.firstOnly k no e.2.1)
  exact e.2.2 2 (by omega) (a.secondOnly k no e.2.1 (e.2.2 0 (by omega)))

theorem inner (a : Longest p n) (hi : 0 < i) (lt : i < n) : ¬ IsLeaf (p i) := by
  intro h
  have e := (a.edge (i - 1) (by omega)).symm
  rw [Nat.sub_add_cancel hi] at e
  exact a.ne (show i - 1 ≤ n by omega) lt (by omega) (h _ _ e (a.edge i lt))

theorem extraLeaf (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (e : Extra p n i y) : IsLeaf y := by
  have lo := a.lower k no e
  have hi := a.reverse.lower k no e.reverse
  have left := (a.edge (i - 1) (by omega)).symm
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at left
  have r := branch_leaf k no e.2.1 left (a.edge i (by omega))
    (e.2.2 _ (by omega)) (e.2.2 _ (by omega)) (a.ne (by omega) (by omega) (by omega))
  exact r.resolve_right fun t ↦ t.elim
    (a.inner (by omega) (by omega)) (a.inner (by omega) (by omega))

theorem extraIndex (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (e : Extra p n i y) : 3 ≤ i ∧ i + 3 ≤ n := by
  have bound {q : ℕ → Node M b} {j : ℕ} (s : Longest q n) (t : Extra q n j y) : 3 ≤ j := by
    have lo := s.lower k no t
    have h := t.1
    by_contra u
    have eq : j = 2 := by omega
    subst j
    exact leaf_three k (s.edge 0 (by omega)) (s.edge 1 (by omega)) t.2.1
      (s.startLeaf k no) (s.extraLeaf k no t)
      (s.ne (by omega) (by omega) (by decide)) (t.2.2 1 (by omega)).symm
  exact ⟨bound a e,by have := bound a.reverse e.reverse; omega⟩

theorem extrasApart (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (e : Extra p n i y) (f : Extra p n j z) (ij : i ≤ j) (ne : y ≠ z) : i + 2 ≤ j := by
  have l := a.extraLeaf k no e
  have r := a.extraLeaf k no f
  by_contra bad
  have u : j = i ∨ j = i + 1 := by omega
  rcases u with rfl|rfl
  · exact ne (leaf_unique k e.2.1 f.2.1 l r)
  exact leaf_three k e.2.1.symm (a.edge i f.1) f.2.1 l r (e.2.2 _ f.1) (f.2.2 _ e.1).symm

def Covered (p : ℕ → Node M b) (n : ℕ) (y : Node M b) :=
  (∃ i ≤ n, y = p i) ∨ ∃ i, Extra p n i y

theorem covers (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (r : (graph M b).Reachable (p 0) y) : Covered p n y := by
  have step {v w} (h : Covered p n v) (e : (graph M b).Adj v w) : Covered p n w := by
    rcases h with ⟨j,h,rfl⟩|⟨j,f⟩
    · by_cases t : ∃ i ≤ n, w = p i
      · exact .inl t
      push Not at t
      exact .inr ⟨j,h,e,t⟩
    exact .inl ⟨j,f.1,a.extraLeaf k no f _ _ e f.2.1.symm⟩
  obtain ⟨w⟩ := r.symm
  suffices ∀ u v, (graph M b).Walk u v → Covered p n v → Covered p n u from
    this _ _ w (.inl ⟨0,Nat.zero_le _,rfl⟩)
  intro u v path
  induction path with
  | nil => exact id
  | cons e _ ih => exact fun m ↦ step (ih m) e.symm

end Longest
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
