/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.RA1042.Diagram
public import Solution.Theory.FastRefinement

@[expose] public section

namespace RACatalog.S2N1.RA1042

open Cslib.RelationAlgebra.FastRef RACert

structure Table where
  n : ℕ
  w : ℕ
  x : ℕ
  y : ℕ
  rows : ℕ
  cols : ℕ

namespace Table
variable (A : Table)

def cls (i : ℕ) : Block := if bit A.x i then 0 else if bit A.y i then 1 else 2

def row (i : ℕ) : ℕ := field A.rows (Nat.mul A.n i) (2 ^ A.n - 1)
def col (i : ℕ) : ℕ := field A.cols (Nat.mul A.n i) (2 ^ A.n - 1)

def diagram : Diagram := ⟨A.n, A.w, A.cls, fun i j => bit (A.row i) j = true⟩

def possibleOut (i : ℕ) : ℕ :=
  if i = 0 then 20 else if i = 1 then 28 else if i = 2 then 18 else
    if i = 3 then 19 else if i = 4 then 15 else 0

def possibleIn (i : ℕ) : ℕ :=
  if i = 0 then 24 else if i = 1 then 28 else if i = 2 then 19 else
    if i = 3 then 18 else if i = 4 then 15 else 0

def pred (i m : ℕ) : Bool := decide (∃ c : Block,
  A.cls i ≠ c ∧ ∀ k : Fin 5, A.cls k = c → bit m k = true)

def allOther (i m : ℕ) : Bool :=
  decide (∀ k : Fin 5, A.cls k ≠ A.cls i → bit m k = true)

def Pair (i j : ℕ) : Prop :=
  (bit (A.row i) j = bit (A.col j) i) ∧
  (bit (A.row i) j = true →
    A.cls i ≠ A.cls j ∧ bit (A.row j) i ≠ true ∧
    (i ≥ 5 → (A.col i &&& (A.row j ||| possibleOut j)) = 0) ∧
    (A.col i &&& A.col j ≠ 0 ∨ (i < 5 ∧ A.pred i (A.col j) = true) ∨
      (j < 5 ∧ A.pred j (A.col i) = true))) ∧
  (A.cls i ≠ A.cls j → bit (A.row i) j ≠ true → bit (A.row j) i ≠ true →
    (if i < 5 ∧ j < 5 then A.col i &&& A.col j
     else (A.col i ||| possibleIn i) &&& (A.col j ||| possibleIn j)) = 0) ∧
  ((5 ≤ i ∨ 5 ≤ j) → i ≠ j → A.cls i = A.cls j →
    A.row i &&& A.col j ≠ 0 ∨ (i < 5 ∧ A.allOther i (A.col j) = true) ∨
      (j < 5 ∧ A.pred j (A.row i) = true))

instance (i j : ℕ) : Decidable (A.Pair i j) := by
  unfold Pair
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)) <;>
    infer_instance

def Header : Prop :=
  (5 ≤ A.w ∧ A.w < A.n) ∧
  (∀ i : Fin 5, A.cls i = if i.val < 2 then 0 else if i.val < 4 then 1 else 2) ∧
  (∀ i j : Fin 5, bit (A.row i) j ≠ true) ∧
  A.cls A.w = 2 ∧ ∀ i : Fin 5,
    (bit (A.row i) A.w = true ↔ i.val = 0) ∧ (bit (A.row A.w) i = true ↔ i.val = 2)

instance : Decidable A.Header := by unfold Header; infer_instance

noncomputable def Present (i : ℕ) : Prop := 5 ≤ i →
  (∀ c : Block, A.cls i ≠ c →
    anyRange A.n (fun k => decide (A.cls k = c) && bit (A.row k) i) = true) ∧
    anyRange A.n (bit (A.row i)) = true

noncomputable instance (i : ℕ) : Decidable (A.Present i) := by unfold Present; infer_instance

noncomputable def check (lo hi : ℕ) : Bool :=
  allRange (Nat.sub hi lo) fun i =>
    force (Nat.add lo i) fun x =>
      decide (A.Present x) && allRange A.n fun j => decide (A.Pair x j)

def Covered (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → A.Present i ∧ ∀ j < A.n, A.Pair i j

theorem covered {lo hi : ℕ} (h : A.check lo hi = true) : A.Covered lo hi := by
  intro i hl hh
  have e := allRange_iff.mp h (i - lo) (by rw [Nat.sub_eq]; omega)
  simpa only [force_eq, Nat.add_eq, Nat.add_sub_cancel' hl, Bool.and_eq_true, decide_eq_true_eq,
    allRange_iff] using e

theorem join {l m h : ℕ} (a : A.Covered l m) (b : A.Covered m h) : A.Covered l h := by
  intro i il ih
  rcases lt_or_ge i m with im|im
  · exact a i il im
  · exact b i im ih

private theorem hit {x y : ℕ} (h : x &&& y ≠ 0) :
    ∃ k, bit x k = true ∧ bit y k = true := by
  by_contra hn
  apply h
  apply Nat.eq_of_testBit_eq
  intro k
  have t : ¬(bit x k = true ∧ bit y k = true) := fun b => hn ⟨k,b⟩
  simp only [bit_eq] at t
  rw [Nat.testBit_and, Nat.zero_testBit]
  exact Bool.eq_false_iff.mpr (fun e => t (Bool.and_eq_true_iff.mp e))

private theorem miss {x y k : ℕ} (h : x &&& y = 0)
    (hx : bit x k = true) (hy : bit y k = true) : False := by
  simp only [bit_eq] at hx hy
  have e := congrArg (fun m => Nat.testBit m k) h
  simp [hx, hy] at e

private theorem extendBit {x y k : ℕ} (h : bit x k = true ∨ bit y k = true) :
    bit (x ||| y) k = true := by
  simpa only [bit_eq, Nat.testBit_or, Bool.or_eq_true] using h

private theorem rowLt {i j : ℕ} (h : bit (A.row i) j = true) : j < A.n := by
  rw [bit_eq, row, testBit_field, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem colLt {i j : ℕ} (h : bit (A.col i) j = true) : j < A.n := by
  rw [bit_eq, col, testBit_field, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem pred_ok {i m} (h : A.pred i m = true) :
    A.diagram.Pred i (fun k => bit m k = true) := by
  unfold pred at h
  obtain ⟨c, hc, he⟩ := of_decide_eq_true h
  exact ⟨c, hc, fun k hk => he ⟨k, hk⟩⟩

private theorem mayBits (p : A.Header) {i j}
    (hr : bit (A.row i) j = bit (A.col j) i)
    (h : A.diagram.May i j) :
    bit (A.row i ||| possibleOut i) j = true ∧ bit (A.col j ||| possibleIn j) i = true := by
  rcases h with h|⟨hi, hj, hd, hn, hm⟩
  · change bit (A.row i) j = true at h
    exact ⟨extendBit (.inl h), extendBit (.inl (hr.symm.trans h))⟩
  have e : ∀ x y : Fin 5, (if x.val < 2 then 0 else if x.val < 4 then 1 else 2 : Block) ≠
      (if y.val < 2 then 0 else if y.val < 4 then 1 else 2 : Block) →
      ¬(x.val = 2 ∧ y.val = 0) → ¬(x.val = 0 ∧ y.val = 3) →
      bit (possibleOut x) y = true ∧ bit (possibleIn y) x = true := by decide +kernel
  change A.cls i ≠ A.cls j at hd
  have eq : ∀ k, k < 5 → A.cls k = if k < 2 then 0 else if k < 4 then 1 else 2 :=
    fun k hk => p.2.1 ⟨k, hk⟩
  rw [eq i hi,eq j hj] at hd
  have ok := e ⟨i,hi⟩ ⟨j,hj⟩ hd hn hm
  exact ⟨extendBit (.inr ok.1), extendBit (.inr ok.2)⟩

theorem valid (p : A.Header) (q : A.Covered 0 A.n) : A.diagram.Valid := by
  have pair (i) (hi : i < A.n) := (q i (Nat.zero_le i) hi).2
  have rev (i) (hi : i < A.n) (j) (hj : j < A.n) :
      bit (A.row i) j = bit (A.col j) i := (pair i hi j hj).1
  have getCol {i j} (hi : i < A.n) (hj : j < A.n) (h : bit (A.col j) i = true) :
      A.diagram.arr i j := (rev i hi j hj).trans h
  have lt {k : ℕ} (hk : k < 5) := hk.trans_le (p.1.1.trans p.1.2.le)
  refine ⟨p.1, fun i hi => p.2.1 ⟨i, hi⟩, fun i hi j hj => p.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩,
    ⟨p.2.2.2.1, fun i hi => p.2.2.2.2 ⟨i, hi⟩⟩,
    fun i hi j hj h => ((pair i hi j hj).2.1 h).1,
    fun i hi j hj h => ((pair i hi j hj).2.1 h).2.1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj k hk h5 h g f
    have r := h.resolve_right (fun e => Nat.not_lt.mpr h5 e.1)
    have s := f.resolve_right (fun e => Nat.not_lt.mpr h5 e.2.1)
    exact miss (((pair i hi j hj).2.1 r).2.2.1 h5)
      ((rev k hk i hi).symm.trans s) (A.mayBits p (rev j hj k hk) g).1
  · intro i hi j hj k hk fresh u v ne
    by_contra! bad
    have m := (pair i hi j hj).2.2.1 ne bad.1 bad.2
    split at m
    · rename_i e
      have f : 5 ≤ k := by omega
      have a := u.resolve_right (fun h => Nat.not_lt.mpr f h.1)
      have b := v.resolve_right (fun h => Nat.not_lt.mpr f h.1)
      exact miss m ((rev k hk i hi).symm.trans a) ((rev k hk j hj).symm.trans b)
    · exact miss m (A.mayBits p (rev k hk i hi) u).2 (A.mayBits p (rev k hk j hj) v).2
  · intro i hi j hj h
    rcases ((pair i hi j hj).2.1 h).2.2.2 with t|⟨e,t⟩|⟨e,t⟩
    · obtain ⟨k,a,b⟩ := hit t
      have hk := A.colLt a
      exact .inl ⟨k,hk,getCol hk hi a,getCol hk hj b⟩
    · obtain ⟨c,d,g⟩ := A.pred_ok t
      exact .inr (.inl ⟨e,c,d,fun k hk y => getCol (lt hk) hj (g k hk y)⟩)
    · obtain ⟨c,d,g⟩ := A.pred_ok t
      exact .inr (.inr ⟨e,c,d,fun k hk y => getCol (lt hk) hi (g k hk y)⟩)
  · intro i hi j hj fresh ne eq
    rcases (pair i hi j hj).2.2.2 fresh ne eq with t|⟨e,t⟩|⟨e,t⟩
    · obtain ⟨k,a,b⟩ := hit t
      have hk := A.rowLt a
      exact .inl ⟨k,hk,a,getCol hk hj b⟩
    · unfold allOther at t
      exact .inr (.inl ⟨e,fun k hk y => getCol (lt hk) hj (of_decide_eq_true t ⟨k,hk⟩ y)⟩)
    · exact .inr (.inr ⟨e,A.pred_ok t⟩)
  · intro i hi h c ne
    obtain ⟨k, hk, he⟩ := anyRange_iff.mp (((q i (Nat.zero_le i) hi).1 h).1 c ne)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact ⟨k, hk, he⟩
  · intro i hi h
    exact anyRange_iff.mp (((q i (Nat.zero_le i) hi).1 h).2)

end Table
end RACatalog.S2N1.RA1042
