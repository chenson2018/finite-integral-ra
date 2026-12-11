/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Defs

/-!
# A census of small graphs

The proofs for the algebras of `Solution.Theory.BoundedStars` look at the graph of one atom on a
set of points, which is triangle-free and has no vertex of degree four (`GraphLaws`). This file
checks a census of such graphs: a list of graphs on `n` vertices such that every graph with these
properties on an `n`-element set is isomorphic to one of the list (`Universal`).

A graph on the vertices below `n ≤ 10` is a number (`edge`): bit `10 * u + v` is set when
`v < u` are adjacent. An enumeration of a set together with the graph that it gives is a
`Named` chart. The census is built one vertex at a time (`grow`): for each graph `g` of the
census on `n` vertices and each set `m` of neighbours of a new vertex `n`, a certificate
(`branchCheck`) shows that the extension has a triangle, or a vertex with four neighbours, or is
isomorphic, by an explicit permutation, to a graph of the census on `n + 1` vertices.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded

/-- The edge `{u, v}` of the graph `g`. -/
def edge (g u v : ℕ) : Bool := g.testBit (10 * max u v + min u v)

/-- The graph `g` on the vertices below `n` with a new vertex `n` whose neighbours are `m`. -/
def adjoin (g m n u v : ℕ) : Bool :=
  if u = n then m.testBit v else if v = n then m.testBit u else edge g u v

/-- The digit `i` in base 16 of `p`. -/
def digit (p i : ℕ) : ℕ := Nat.land (Nat.shiftRight p (4 * i)) 15

/-- The properties of the graphs of the census: symmetric, loopless, triangle-free and without
a vertex of four neighbours. -/
structure GraphLaws {X : Type*} (E : X → X → Bool) : Prop where
  symm : ∀ x y, E x y = E y x
  diag : ∀ x, E x x = false
  triangle : ∀ x y z, E x y = true → E y z = true → E x z = true → False
  four : ∀ u (p : Fin 4 → X), Function.Injective p → (∀ i, E u (p i) = true) → False

/-- An injective enumeration `point` of the set `S` by the numbers below `n`, under which the
relation `E` is the graph `g`. Outside the numbers below `n` the enumeration is immaterial. -/
structure Named {X : Type*} (E : X → X → Bool) (S : Set X) (n g : ℕ) where
  /-- The point of a number. -/
  point : ℕ → X
  inj : ∀ i, i < n → ∀ j, j < n → point i = point j → i = j
  covers : ∀ y, y ∈ S ↔ ∃ i, i < n ∧ point i = y
  fits : ∀ i, i < n → ∀ j, j < n → E (point i) (point j) = edge g i j

/-- The certificate `cert` for the extension of the graph `g` on `n` vertices by a vertex with
the neighbours `m`. Its lowest digit in base 16 is the kind: `0` for a triangle, given by the
next three digits; `1` for a vertex with four neighbours, given by the next five digits;
otherwise an isomorphism onto the graph `j` of `next`, where `j` is the number above bit 48 and
the digits from the second on give the image of each vertex. -/
def branchCheck (next : Bank ℕ) (count n g m cert : ℕ) : Bool :=
  let e := adjoin g m n
  let v := digit (cert / 16)
  if cert % 16 = 0 then
    decide (v 0 ≤ n ∧ v 1 ≤ n ∧ v 2 ≤ n) && e (v 0) (v 1) && e (v 1) (v 2) && e (v 0) (v 2)
  else if cert % 16 = 1 then
    decide (v 0 ≤ n) && allN 4 (fun j => decide (v (j + 1) ≤ n) && e (v 0) (v (j + 1)) &&
      allN j (fun k => decide (v (j + 1) ≠ v (k + 1))))
  else
    let j := Nat.shiftRight cert 48
    let p := v
    decide (j < count) && allN (n + 1) (fun u => decide (p u ≤ n) &&
      allN (n + 1) (fun w => decide (p u = p w → u = w) &&
        (edge (next.read j) u w == e (p u) (p w))))

/-- A certificate that passes `branchCheck` gives a chart of the extended graph by a graph of
`next`, or a contradiction. -/
theorem exists_named_of_branchCheck {X : Type*} {E : X → X → Bool} (law : GraphLaws E)
    {n g m c count : ℕ} {next : Bank ℕ} {v : ℕ → X}
    (inj : ∀ i, i ≤ n → ∀ j, j ≤ n → v i = v j → i = j)
    (chart : ∀ i, i ≤ n → ∀ j, j ≤ n → E (v i) (v j) = adjoin g m n i j)
    (ok : branchCheck next count n g m c = true) :
    ∃ j, j < count ∧ Nonempty (Named E {x | ∃ i, i ≤ n ∧ v i = x} (n + 1) (next.read j)) := by
  unfold branchCheck at ok
  dsimp only at ok
  split at ok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hu, hv, hw⟩, a⟩, b⟩, d⟩ := ok
    exact False.elim (law.triangle _ _ _ ((chart _ hu _ hv).trans a)
      ((chart _ hv _ hw).trans b) ((chart _ hu _ hw).trans d))
  · split at ok
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨base, rest⟩ := ok
      let q (i : Fin 4) := digit (c / 16) (i.val + 1)
      have facts (i : Fin 4) := allN_ok rest i.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at facts
      have strict (i j : Fin 4) (lt : i < j) : q j ≠ q i :=
        of_decide_eq_true (allN_ok (facts j).2 lt)
      have qi : Function.Injective (fun i => v (q i)) := by
        intro i j eq
        have same := inj _ (facts i).1.1 _ (facts j).1.1 eq
        rcases lt_trichotomy i j with l | l | l
        · exact (strict i j l same.symm).elim
        · exact l
        · exact (strict j i l same).elim
      exact False.elim
        (law.four _ _ qi (fun i => (chart _ base _ (facts i).1.1).trans (facts i).1.2))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨inrange, ok⟩ := ok
      let p := digit (c / 16)
      have data (i : Fin (n + 1)) := allN_ok ok i.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at data
      have both (i j : Fin (n + 1)) := allN_ok (data i).2 j.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at both
      let f (i : Fin (n + 1)) : Fin (n + 1) := ⟨p i, Nat.lt_succ_of_le (data i).1⟩
      have injf : Function.Injective f := by
        intro i j h
        exact Fin.ext ((both i j).1 (congrArg Fin.val h))
      have sur := Finite.surjective_of_injective injf
      refine ⟨_, inrange, ⟨⟨fun i => v (p i), ?_, ?_, ?_⟩⟩⟩
      · intro i hi j hj eq
        exact (both ⟨i, hi⟩ ⟨j, hj⟩).1 (inj _ (data ⟨i, hi⟩).1 _ (data ⟨j, hj⟩).1 eq)
      · intro x
        constructor
        · rintro ⟨i, hi, rfl⟩
          obtain ⟨k, e⟩ := sur ⟨i, Nat.lt_succ_of_le hi⟩
          exact ⟨k, k.isLt, congrArg v (congrArg Fin.val e)⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨_, (data ⟨i, hi⟩).1, rfl⟩
      · intro i hi j hj
        exact (chart _ (data ⟨i, hi⟩).1 _ (data ⟨j, hj⟩).1).trans (both ⟨i, hi⟩ ⟨j, hj⟩).2.symm

/-- The number whose bit `i` is `f i`, for `i < n`. -/
def bits (f : ℕ → Bool) (n : ℕ) : ℕ := Nat.rec 0 (fun i z => Nat.lor z (if f i then 2 ^ i else 0)) n

/-- `bits f n` has `n` bits. -/
theorem bits_lt (f : ℕ → Bool) (n : ℕ) : bits f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    change Nat.lor (bits f n) (if f n then 2 ^ n else 0) < 2 ^ (n + 1)
    apply Nat.or_lt_two_pow
    · rw [pow_succ]
      omega
    · split <;> rw [pow_succ] <;> have := Nat.two_pow_pos n <;> omega

/-- The bits of `bits f n`. -/
theorem testBit_bits (f : ℕ → Bool) {i n : ℕ} (lt : i < n) : (bits f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((bits f n) ||| (if f n then 2 ^ n else 0)).testBit i = f i
    rw [Nat.testBit_or]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | eq
    · rw [ih l]
      split <;> simp [show n ≠ i by omega]
    · subst i
      have z : (bits f n).testBit n = false := Nat.testBit_lt_two_pow (bits_lt f n)
      rw [z]
      cases h : f n <;> simp

/-- The graphs `current.read j` for `j < count` are a census of the graphs with `Laws` on `n`
points: every such graph on an `n`-element set has a `Named` chart by one of them. -/
def Universal (current : Bank ℕ) (count n : ℕ) : Prop :=
  ∀ {X : Type} (E : X → X → Bool), GraphLaws E → ∀ (S : Finset X), S.card = n →
    Nonempty X → ∃ j, j < count ∧ Nonempty (Named E (S : Set X) n (current.read j))

/-- The census of the graphs on no vertices. -/
theorem universal_zero : Universal (.leaf 0) 1 0 := by
  intro X E law S card inhabited
  classical
  have eq := Finset.card_eq_zero.mp card
  subst S
  exact ⟨0, by decide, ⟨⟨fun _ => inhabited.some, by simp, by simp, by simp⟩⟩⟩

/-- A census on `n + 1` vertices from a census on `n` vertices, with a certificate
`trace i m` for each graph `i` of the census on `n` vertices and each set of neighbours `m` of
the new vertex. -/
theorem Universal.grow {old next : Bank ℕ} {cnt total n : ℕ} (prev : Universal old cnt n)
    (trace : ℕ → ℕ → ℕ)
    (pass : ∀ i, i < cnt →
      allN (2 ^ n) (fun m => branchCheck next total n (old.read i) m (trace i m)) = true) :
    Universal next total (n + 1) := by
  classical
  intro X E law S size inhabited
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let T := S.erase y
  have ct : T.card = n := by simp [T, Finset.card_erase_of_mem hy, size]
  obtain ⟨i, hi, ⟨N⟩⟩ := prev E law T ct inhabited
  let u (j : ℕ) := if j = n then y else N.point j
  have not_y (j) (hj : j < n) : N.point j ≠ y := by
    intro eq
    have h := (N.covers y).2 ⟨j, hj, eq⟩
    simp [T] at h
  have inj : ∀ a, a ≤ n → ∀ b, b ≤ n → u a = u b → a = b := by
    intro a ha b hb eq
    by_cases ea : a = n <;> by_cases eb : b = n
    · omega
    · simp only [ea, eb, ↓reduceIte, u] at eq
      exact (not_y b (by omega) eq.symm).elim
    · simp only [ea, eb, ↓reduceIte, u] at eq
      exact (not_y a (by omega) eq).elim
    · exact N.inj a (by omega) b (by omega) (by simpa [u, ea, eb] using eq)
  let m := bits (fun j => E y (N.point j)) n
  have mn : m.testBit n = false := Nat.testBit_lt_two_pow (bits_lt _ n)
  have chart (a) (ha : a ≤ n) (b) (hb : b ≤ n) :
      E (u a) (u b) = adjoin (old.read i) m n a b := by
    by_cases ea : a = n <;> by_cases eb : b = n
    · simp [u, ea, eb, adjoin, law.diag, mn]
    · simp [u, ea, eb, adjoin, m, testBit_bits _ (by omega : b < n)]
    · simp [u, ea, eb, adjoin, m, testBit_bits _ (by omega : a < n), law.symm (N.point a) y]
    · simpa [u, ea, eb, adjoin] using N.fits a (by omega) b (by omega)
  have setEq : {x | ∃ j, j ≤ n ∧ u j = x} = (S : Set X) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases e : j = n
      · simpa [u, e] using hy
      · have h := (N.covers (N.point j)).2 ⟨j, by omega, rfl⟩
        simpa [u, e] using Finset.mem_of_mem_erase h
    · intro hx
      by_cases e : x = y
      · exact ⟨n, le_rfl, by simp [u, e]⟩
      · obtain ⟨j, hj, eq⟩ := (N.covers x).1 (Finset.mem_erase.mpr ⟨e, hx⟩)
        exact ⟨j, by omega, by simpa [u, show j ≠ n by omega] using eq⟩
  obtain ⟨k, hk, h⟩ := exists_named_of_branchCheck law inj chart
    (allN_ok (pass i hi) (bits_lt _ n))
  rw [setEq] at h
  exact ⟨k, hk, h⟩

end Bounded

end Cslib.RelationAlgebra
