/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.FarGraphs

/-!
# Larger censuses of far graphs

The census of `Solution.Theory.FarGraphs` checks an isomorphism of an extended graph onto a graph
of the census on all ordered pairs of vertices. Both graphs are symmetric, so it suffices to
compare the pairs `w < u` and the diagonal (`branchCheckSym`), which halves the work. For the
larger censuses the certificates of one level are also split into parts, each about a range of
the graphs of the level below (`Pass`, `pass_of`), so that they can be checked separately
(`Universal.growPass`).
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded

/-- `branchCheck` with the comparison of the isomorphism case restricted to the pairs `w < u` and
the diagonal. -/
def branchCheckSym (next : Bank ℕ) (count n g m cert : ℕ) : Bool :=
  if cert % 16 = 0 ∨ cert % 16 = 1 then branchCheck next count n g m cert
  else
    let e := adjoin g m n
    let p := digit (cert / 16)
    let h := next.read (Nat.shiftRight cert 48)
    decide (Nat.shiftRight cert 48 < count) && allN (n + 1) (fun u => decide (p u ≤ n) &&
      (edge h u u == e (p u) (p u)) &&
        allN u (fun w => decide (p u ≠ p w) && (edge h u w == e (p u) (p w))))

theorem edge_comm (g u v : ℕ) : edge g u v = edge g v u := by
  unfold edge
  rw [max_comm, min_comm]

theorem adjoin_comm (g m n u v : ℕ) : adjoin g m n u v = adjoin g m n v u := by
  unfold adjoin
  by_cases hu : u = n <;> by_cases hv : v = n
  · subst hu hv
    rfl
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv, edge_comm g u v]

/-- A certificate that passes `branchCheckSym` passes `branchCheck`. -/
theorem branchCheck_of_sym {next : Bank ℕ} {count n g m cert : ℕ}
    (ok : branchCheckSym next count n g m cert = true) :
    branchCheck next count n g m cert = true := by
  unfold branchCheckSym at ok
  split at ok
  · exact ok
  · rename_i kind
    unfold branchCheck
    simp only [show cert % 16 ≠ 0 by omega, show cert % 16 ≠ 1 by omega, ite_false]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨lt, rows⟩ := ok
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨lt, allN_intro fun u hu => ?_⟩
    have ru := allN_ok rows hu
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ru
    obtain ⟨⟨range, diag⟩, below⟩ := ru
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true range, allN_intro fun w hw => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases lt_trichotomy w u with l | rfl | l
    · have rw := allN_ok below l
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at rw
      exact ⟨fun eq => (rw.1 eq).elim, rw.2⟩
    · exact ⟨fun _ => rfl, diag⟩
    · have rw := allN_ok rows hw
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at rw
      have rwu := allN_ok rw.2 l
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at rwu
      exact ⟨fun eq => (rwu.1 eq.symm).elim,
        (edge_comm _ _ _).trans (rwu.2.trans (adjoin_comm _ _ _ _ _))⟩

/-- The graph `i` of `old` has certificates for all sets of neighbours of a new vertex. -/
def Pass (old next : Bank ℕ) (total n i : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, allN (2 ^ n) (fun m => branchCheckSym next total n (old.read i) m (c m)) = true

/-- The certificates `l` of the extensions of the graph `g` by the sets of neighbours `m`,
`m + 1`, ... pass `branchCheckSym`; the list is read once, not by index. -/
def checkList (next : Bank ℕ) (total n g : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | m, c :: r => branchCheckSym next total n g m c && checkList next total n g (m + 1) r

theorem checkList_ok {next : Bank ℕ} {total n g : ℕ} :
    ∀ (l : List ℕ) (m₀ : ℕ), checkList next total n g m₀ l = true →
      ∀ k, k < l.length → branchCheckSym next total n g (m₀ + k) (l.getD k 0) = true
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | c :: r, m₀, h, k, hk => by
    simp only [checkList, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := checkList_ok r (m₀ + 1) h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- The certificates `l` of all `2 ^ n` sets of neighbours of a new vertex for the graph `g`. -/
def pageCheck (next : Bank ℕ) (total n g : ℕ) (l : List ℕ) : Bool :=
  (l.length == 2 ^ n) && checkList next total n g 0 l

/-- The certificates `pages` of the graphs `a` to `a + b - 1` of `old`. -/
theorem pass_of {old next : Bank ℕ} {total n : ℕ} (pages : Bank (List ℕ)) (a b : ℕ)
    (ok : ∀ i, i < b → pageCheck next total n (old.read (i + a)) (pages.read i) = true)
    (i : ℕ) (lo : a ≤ i) (hi : i < a + b) : Pass old next total n i := by
  have e : i - a + a = i := by omega
  have h := ok (i - a) (by omega)
  rw [e] at h
  simp only [pageCheck, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun m => (pages.read (i - a)).getD m 0, allN_intro fun m hm => ?_⟩
  have := checkList_ok _ 0 h.2 m (by omega)
  simpa using this

/-- `Universal.grow` with certificates for each graph of the level below. -/
theorem Universal.growPass {old next : Bank ℕ} {cnt total n : ℕ} (prev : Universal old cnt n)
    (pass : ∀ i, i < cnt → Pass old next total n i) : Universal next total (n + 1) := by
  intro X E law S size inhabited
  classical
  let trace (i m : ℕ) : ℕ := if h : i < cnt then (pass i h).choose m else 0
  refine Universal.grow prev trace (fun i hi => ?_) E law S size inhabited
  have ok := (pass i hi).choose_spec
  refine allN_intro fun m hm => ?_
  simp only [trace, hi, dite_true]
  exact branchCheck_of_sym (allN_ok ok hm)

end Bounded

end Cslib.RelationAlgebra
