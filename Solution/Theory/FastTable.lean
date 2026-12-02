/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.FastRefinement
import Mathlib.Tactic.Ring

/-!
# Fast checks of finite tables

`IntegralAtom.representable_of_table` checks a table of atoms on `N` points with
`CycleCode.checkTable`, which loops over the triples of points; its kernel evaluation takes
about `N ^ 3` steps, minutes and gigabytes for 73 points.
`IntegralAtom.representable_of_fastTable` has the same conclusion and checks the table by a
computation on long numbers in which each point `x` and atom `a` take a handful of operations
that the kernel computes natively.

* The table is given by one bit matrix for each diversity atom `c`: row `x` is the set of the
  points `y` with the atom `c` from `x` to `y`, written as the base `2 ^ 64` digits of a list
  (`FastRef.words`). The rows are stored in fields of `W = N + k + 1` bits, where `k` is the
  number of atoms (`mat`). The matrix of the identity atom is the diagonal.
  `checkPartition` checks that the matrices partition the pairs of points.
* For a point `x` and an atom `a`, `checkRow` compares two numbers with a field for each atom
  `b` and point `y`. In the first, the field holds the points `z` with the atom `a` from `x` to
  `z` and the atom `b˘` from `y` to `z`, the intersection of row `x` of `mat a` and row `y` of
  `mat b˘`, for all `b` and `y` at once; adding `2 ^ (W - 1) - 1` to each field sets the top bit
  of the field exactly when it is not empty. In the second, the top bit is set when `(a, b, c)`
  is a cycle, where `c` is the atom from `x` to `y`. The two agree for all `x` and `a` exactly
  when the table is a network: the case `a = 0` gives that the atom from `y` to `x` is the
  converse of the atom from `x` to `y`.
* The check of the rows can be split into ranges of points (`checkRows`), each meant to be a
  separate theorem, a separate `decide +kernel`, so that the kernel drops its cache between
  them (with `Elab.async false`); `covered_of_checkRows` and `covered_join` assemble them.
* Repeated fields are computed by a division (`ones`), and the loops are written with recursors
  and the functions on natural numbers that the kernel computes natively.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace FastTable

open RACert FastRef CycleCode

/-! ### Numbers made of fields -/

/-- `∑ t < m, 2 ^ (t * w)`: a one in each of `m` fields of `w` bits. -/
def onesR (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ w * onesR w m + 1

/-- `onesR w m`, computed by a division. -/
noncomputable def ones (w m : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul m w)) 1) (Nat.sub (Nat.shiftLeft 1 w) 1)

/-- `2 ^ n - 1`. -/
noncomputable def low (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

theorem low_eq (n : ℕ) : low n = 2 ^ n - 1 := by
  simp [low, Nat.sub_eq, Nat.shiftLeft_eq]

theorem onesR_mul (w m : ℕ) : onesR w m * (2 ^ w - 1) = 2 ^ (m * w) - 1 := by
  induction m with
  | zero => simp [onesR]
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ (m * w) := Nat.one_le_two_pow
    have h2 : 2 ^ w ≤ 2 ^ w * 2 ^ (m * w) := Nat.le_mul_of_pos_right _ h1
    have h3 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    rw [onesR, Nat.add_mul, Nat.mul_assoc, ih, Nat.one_mul, Nat.succ_mul, Nat.pow_add,
      Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2 ^ (m * w))]
    omega

theorem ones_eq {w : ℕ} (hw : 0 < w) (m : ℕ) : ones w m = onesR w m := by
  have h : 0 < 2 ^ w - 1 := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  change (1 <<< (m * w) - 1) / (1 <<< w - 1) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, ← onesR_mul,
    Nat.mul_div_cancel _ h]

/-- `X` in each of `m` fields of `w` bits. -/
theorem testBit_mul_onesR {w X : ℕ} (hX : X < 2 ^ w) (m t : ℕ) {j : ℕ} (hj : j < w) :
    (X * onesR w m).testBit (t * w + j) = (decide (t < m) && X.testBit j) := by
  induction m generalizing t with
  | zero => simp [onesR]
  | succ m ih =>
    have e : X * onesR w (m + 1) = 2 ^ w * (X * onesR w m) + X := by
      rw [onesR, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ hX]
    cases t with
    | zero => simp [hj]
    | succ t =>
      have h1 : ¬ ((t + 1) * w + j < w) := by rw [Nat.succ_mul]; omega
      have h2 : (t + 1) * w + j - w = t * w + j := by rw [Nat.succ_mul]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), h2, ih]
      simp

theorem testBit_onesR {w : ℕ} (m t : ℕ) {j : ℕ} (hj : j < w) :
    (onesR w m).testBit (t * w + j) = (decide (t < m) && decide (j = 0)) := by
  have h := testBit_mul_onesR (Nat.one_lt_two_pow (by omega : w ≠ 0)) m t hj
  rw [Nat.one_mul] at h
  rw [h]
  cases j with
  | zero => simp
  | succ j => simp [Nat.testBit_succ]

theorem testBit_onesR_mul {w : ℕ} (hw : 0 < w) (m t : ℕ) :
    (onesR w m).testBit (t * w) = decide (t < m) := by
  have h := testBit_onesR m t hw
  rw [Nat.add_zero] at h
  simp [h]

theorem testBit_onesR_iff {w : ℕ} (hw : 0 < w) (m p : ℕ) :
    (onesR w m).testBit p = true ↔ p % w = 0 ∧ p / w < m := by
  have e : p / w * w + p % w = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p w
  conv_lhs => rw [← e]
  rw [testBit_onesR m _ (Nat.mod_lt p hw)]
  simp [and_comm]

theorem pos_eq {W a b a' b' : ℕ} (hb : b < W) (hb' : b' < W) (h : a * W + b = a' * W + b') :
    a = a' ∧ b = b' := by
  have hW : 0 < W := by omega
  have e1 : (a * W + b) / W = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e2 : (a' * W + b') / W = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hb', Nat.zero_add]
  have : a = a' := by rw [← e1, ← e2, h]
  subst this
  exact ⟨rfl, by omega⟩

theorem testBit_lt_succ {v d : ℕ} (h : v < 2 ^ (d + 1)) : v.testBit d = decide (2 ^ d ≤ v) := by
  by_cases hv : 2 ^ d ≤ v
  · rw [decide_eq_true hv]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hv h
  · rw [decide_eq_false hv]
    exact Nat.testBit_lt_two_pow (by omega)

/-- Adding `2 ^ d - 1` to each field of `d + 1` bits whose top bit is clear sets the top bit
exactly when the field is not zero. -/
theorem testBit_add_onesR {d : ℕ} (m : ℕ) {X : ℕ}
    (hX : ∀ t < m, X.testBit (t * (d + 1) + d) = false) {t : ℕ} (ht : t < m) :
    (X + (2 ^ d - 1) * onesR (d + 1) m).testBit (t * (d + 1) + d) =
      decide (∃ j < d, X.testBit (t * (d + 1) + j) = true) := by
  induction m generalizing X t with
  | zero => omega
  | succ m ih =>
    have hd : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hw : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlo : X % 2 ^ (d + 1) < 2 ^ d := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [Nat.testBit_mod_two_pow]
      by_cases h : i < d + 1
      · have e : i = 0 * (d + 1) + d := by omega
        rw [e, hX 0 (by omega)]
        simp
      · simp [h]
    have key : ∀ c q r P o : ℕ, X = P * q + r →
        X + c * (P * o + 1) = P * (q + c * o) + (r + c) := by
      intro c q r P o h
      subst h
      ring
    rw [onesR, key _ _ _ _ _ (Nat.div_add_mod X (2 ^ (d + 1))).symm]
    have hlo' : X % 2 ^ (d + 1) + (2 ^ d - 1) < 2 ^ (d + 1) := by omega
    rw [Nat.testBit_two_pow_mul_add _ hlo']
    cases t with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show d < d + 1 by omega)), testBit_lt_succ hlo',
        decide_eq_decide]
      constructor
      · intro h
        obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (x := X % 2 ^ (d + 1)) (by omega)
        have hjd : j < d := by
          by_contra hjd
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo
            (Nat.pow_le_pow_right (by decide) (by omega)))] at hj
          exact Bool.false_ne_true hj
        rw [Nat.testBit_mod_two_pow] at hj
        exact ⟨j, hjd, by simp at hj; simpa using hj.2⟩
      · rintro ⟨j, hj, h⟩
        have : (X % 2 ^ (d + 1)).testBit j = true := by
          rw [Nat.testBit_mod_two_pow]
          simp [h, show j < d + 1 by omega]
        have : X % 2 ^ (d + 1) ≠ 0 := by
          intro h0
          rw [h0, Nat.zero_testBit] at this
          exact Bool.false_ne_true this
        omega
    | succ t =>
      have h1 : ¬ ((t + 1) * (d + 1) + d < d + 1) := by rw [Nat.succ_mul]; omega
      have h2 : (t + 1) * (d + 1) + d - (d + 1) = t * (d + 1) + d := by
        rw [Nat.succ_mul]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), h2,
        ih (X := X / 2 ^ (d + 1)) (t := t) ?_ (by omega), decide_eq_decide]
      · refine exists_congr fun j => and_congr_right fun _ => ?_
        rw [Nat.testBit_div_two_pow,
          show t * (d + 1) + j + (d + 1) = (t + 1) * (d + 1) + j by rw [Nat.succ_mul]; omega]
      · intro t' ht'
        rw [Nat.testBit_div_two_pow,
          show t' * (d + 1) + d + (d + 1) = (t' + 1) * (d + 1) + d by rw [Nat.succ_mul]; omega]
        exact hX _ (by omega)

theorem testBit_lorRange_iff {n : ℕ} {f : ℕ → ℕ} {i : ℕ} :
    (lorRange n f).testBit i = true ↔ ∃ c < n, (f c).testBit i = true := by
  induction n with
  | zero =>
    change (0 : ℕ).testBit i = true ↔ _
    simp
  | succ n ih =>
    change (f n ||| lorRange n f).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨c, hc, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨c, by omega, h⟩
    · rintro ⟨c, hc, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
      · exact Or.inr ⟨c, hc, h⟩
      · exact Or.inl h

theorem bits_lt (f : ℕ → Bool) (m : ℕ) : bits f m < 2 ^ m :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_bits]
    simp [show ¬ i < m by omega]

/-! ### The table -/

/-- `N + k`, the bits of a field below its top bit. -/
noncomputable def dw (k N : ℕ) : ℕ := Nat.add N k

/-- `N + k + 1`, the width of a field. -/
noncomputable def fw (k N : ℕ) : ℕ := Nat.succ (Nat.add N k)

/-- The matrix with the rows `rows`, each the number with the base `2 ^ 64` digits of a list,
row `x` at bit `x * W`. -/
noncomputable def matOf (W : ℕ) (rows : List (List ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun r _ acc => Nat.lor (words r) (Nat.shiftLeft acc W)) rows

/-- The matrix of the atom `c`, with the rows in fields of `fw k N` bits: the diagonal for
`c = 0`, and otherwise given by entry `c - 1` of `B`. -/
noncomputable def mat (k N : ℕ) (B : List (List (List ℕ))) (c : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (ones (Nat.succ (fw k N)) N)
    (fun c' _ => matOf (fw k N) (nth [] B c')) c

/-- Check that the matrices `mat k N B c` for `c < k` partition the pairs of the `N > 0`
points: their union is the full matrix and they are pairwise disjoint. -/
noncomputable def checkPartition (k N : ℕ) (B : List (List (List ℕ))) : Bool :=
  Nat.ble 1 N && Nat.beq (lorRange k (mat k N B)) (Nat.mul (low N) (ones (fw k N) N)) &&
    allRange k fun c => allRange c fun c' => Nat.beq (Nat.land (mat k N B c) (mat k N B c')) 0

/-- Row `x` of the matrix of `c`: the points `y` with the atom `c` from `x` to `y`. -/
noncomputable def rowSet (k N : ℕ) (B : List (List (List ℕ))) (c x : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (mat k N B c) (Nat.mul x (fw k N))) (low N)

/-- The atoms of row `x`, one-hot: bit `y * W + c` is set when `c` is the atom from `x` to
`y`. -/
noncomputable def oneHot (k N : ℕ) (B : List (List (List ℕ))) (x : ℕ) : ℕ :=
  lorRange k fun c => Nat.shiftLeft
    (Nat.land (Nat.mul (rowSet k N B c x) (ones (dw k N) N)) (ones (fw k N) N)) c

/-- The blocks `f b` for `b < k`, each of `N` fields. -/
noncomputable def blocks (k N : ℕ) (f : ℕ → ℕ) : ℕ :=
  cat (Nat.mul N (fw k N)) (low (Nat.mul N (fw k N))) f k

/-- The top bits of the `k * N` fields of `X + H`, where `H` holds `2 ^ (W - 1) - 1` in each
field. -/
noncomputable def nz (k N X : ℕ) : ℕ :=
  Nat.land (Nat.add X (Nat.mul (low (dw k N)) (ones (fw k N) (Nat.mul k N))))
    (Nat.shiftLeft (ones (fw k N) (Nat.mul k N)) (dw k N))

/-- Check row `x` of the table: for every atom `a`, the field of `(b, y)` of the first number is
not empty exactly when `(a, b, c)` is a cycle, where `c` is the atom from `x` to `y`. -/
noncomputable def checkRow (C : CycleCode) (N : ℕ) (B : List (List (List ℕ))) (x : ℕ) : Bool :=
  force x fun x =>
  force (blocks C.k N fun _ => oneHot C.k N B x) fun O =>
  allRange C.k fun a =>
    Nat.beq
      (nz C.k N (Nat.land (Nat.mul (rowSet C.k N B a x) (ones (fw C.k N) (Nat.mul C.k N)))
        (blocks C.k N fun b => mat C.k N B (C.conv b))))
      (nz C.k N (Nat.land O
        (blocks C.k N fun b => Nat.mul (bits (fun c => C.cyc a b c) C.k) (ones (fw C.k N) N))))

/-- Check the rows `x` with `lo ≤ x < hi`. -/
noncomputable def checkRows (C : CycleCode) (N : ℕ) (B : List (List (List ℕ))) (lo hi : ℕ) :
    Bool :=
  allRange (Nat.sub hi lo) fun i => checkRow C N B (Nat.add lo i)

/-- The rows `x` with `lo ≤ x < hi` pass `checkRow`. -/
def Covered (C : CycleCode) (N : ℕ) (B : List (List (List ℕ))) (lo hi : ℕ) : Prop :=
  ∀ x, lo ≤ x → x < hi → checkRow C N B x = true

theorem covered_of_checkRows {C : CycleCode} {N : ℕ} {B : List (List (List ℕ))} {lo hi : ℕ}
    (h : checkRows C N B lo hi = true) : Covered C N B lo hi := by
  intro x hlo hhi
  have := allRange_iff.mp h (x - lo) (by rw [Nat.sub_eq]; omega)
  rwa [Nat.add_eq, Nat.add_sub_cancel' hlo] at this

theorem covered_join {C : CycleCode} {N : ℕ} {B : List (List (List ℕ))} {lo m hi : ℕ}
    (h₁ : Covered C N B lo m) (h₂ : Covered C N B m hi) : Covered C N B lo hi := by
  intro x hlo hhi
  by_cases hx : x < m
  · exact h₁ x hlo hx
  · exact h₂ x (by omega) hhi

/-! ### Soundness -/

/-- The last `c < m` with `f c`. -/
def findLab (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | c + 1 => if f c then c else findLab f c

theorem findLab_eq {f : ℕ → Bool} {m c : ℕ} (hc : c < m) (hf : f c = true)
    (hu : ∀ c' < m, f c' = true → c' = c) : findLab f m = c := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [findLab]
    by_cases hm : f m = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
      exact hu m (by omega) hm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
      have hcm : c ≠ m := fun e => hm (e ▸ hf)
      exact ih (by omega) fun c' hc' h => hu c' (by omega) h

/-- The atom from `x` to `y`. -/
noncomputable def label (k N : ℕ) (B : List (List (List ℕ))) (x y : ℕ) : ℕ :=
  findLab (fun c => (mat k N B c).testBit (x * fw k N + y)) k

section

variable {k N : ℕ} {B : List (List (List ℕ))}

theorem fw_eq : fw k N = dw k N + 1 := rfl

theorem dw_eq : dw k N = N + k := rfl

theorem fw_pos : 0 < fw k N := Nat.succ_pos _

theorem pos_lt {y j : ℕ} (hy : y < N) (hj : j < fw k N) : y * fw k N + j < N * fw k N :=
  calc y * fw k N + j < y * fw k N + fw k N := by omega
    _ = (y + 1) * fw k N := by rw [Nat.succ_mul]
    _ ≤ N * fw k N := Nat.mul_le_mul_right _ hy

theorem testBit_blocks {f : ℕ → ℕ} {b y j : ℕ} (hb : b < k) (hy : y < N) (hj : j < fw k N) :
    (blocks k N f).testBit ((b * N + y) * fw k N + j) = (f b).testBit (y * fw k N + j) := by
  have e : (b * N + y) * fw k N + j = Nat.mul N (fw k N) * b + (y * fw k N + j) := by
    simp only [Nat.mul_eq]; ring
  rw [e, blocks, testBit_cat (L := Nat.mul N (fw k N)) (by rw [low_eq]) _ _ (pos_lt hy hj)]
  simp [hb]

theorem testBit_blocks' {f : ℕ → ℕ} {t j : ℕ} (ht : t < k * N) (hj : j < fw k N) :
    (blocks k N f).testBit (t * fw k N + j) = (f (t / N)).testBit (t % N * fw k N + j) := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at ht
    · exact h
  have e : t = t / N * N + t % N := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t N).symm
  conv_lhs => rw [e]
  exact testBit_blocks (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) (Nat.mod_lt _ hN) hj

theorem testBit_mat_zero {x y : ℕ} (hx : x < N) (hy : y < N) :
    (mat k N B 0).testBit (x * fw k N + y) = decide (x = y) := by
  change (ones (fw k N + 1) N).testBit _ = _
  rw [ones_eq (Nat.succ_pos _), Bool.eq_iff_iff, testBit_onesR_iff (Nat.succ_pos _),
    decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have e := Nat.div_add_mod (x * fw k N + y) (fw k N + 1)
    have h1' : (x * fw k N + y) % (fw k N + 1) = 0 := h1
    rw [h1', Nat.add_zero, Nat.mul_comm, Nat.mul_add, Nat.mul_one] at e
    have hN : N < fw k N := by rw [fw_eq, dw_eq]; omega
    have hq : (x * fw k N + y) / (fw k N + 1) < fw k N := by
      have h2' : (x * fw k N + y) / (fw k N + 1) < N := h2
      omega
    have := pos_eq hq (by omega) e
    omega
  · rintro rfl
    have e : x * fw k N + x = x * (fw k N + 1) := by ring
    rw [e, Nat.mul_mod_left, Nat.mul_div_cancel _ (Nat.succ_pos _)]
    exact ⟨rfl, hx⟩

theorem testBit_full {p : ℕ} :
    (Nat.mul (low N) (ones (fw k N) N)).testBit p = true ↔ p % fw k N < N ∧ p / fw k N < N := by
  have e : p / fw k N * fw k N + p % fw k N = p := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p _
  have hl : low N < 2 ^ fw k N := by
    rw [low_eq]
    have : 2 ^ N ≤ 2 ^ fw k N := Nat.pow_le_pow_right (by decide) (by rw [fw_eq, dw_eq]; omega)
    have : 0 < 2 ^ N := Nat.two_pow_pos N
    omega
  conv_lhs => rw [← e]
  rw [Nat.mul_eq, ones_eq fw_pos, testBit_mul_onesR hl _ _ (Nat.mod_lt _ fw_pos), low_eq,
    Nat.testBit_two_pow_sub_one]
  simp [and_comm]

variable (hP : checkPartition k N B = true)
include hP

theorem pos_of_checkPartition : 0 < N := by
  simp only [checkPartition, Bool.and_eq_true, Nat.ble_eq] at hP
  exact hP.1.1

theorem mat_sub {c p : ℕ} (hc : c < k) (h : (mat k N B c).testBit p = true) :
    p % fw k N < N ∧ p / fw k N < N := by
  simp only [checkPartition, Bool.and_eq_true] at hP
  rw [← testBit_full, ← Nat.eq_of_beq_eq_true hP.1.2]
  exact testBit_lorRange_iff.mpr ⟨c, hc, h⟩

theorem mat_cover {x y : ℕ} (hx : x < N) (hy : y < N) :
    ∃ c < k, (mat k N B c).testBit (x * fw k N + y) = true := by
  simp only [checkPartition, Bool.and_eq_true] at hP
  have hy' : y < fw k N := by rw [fw_eq, dw_eq]; omega
  have e1 : (x * fw k N + y) % fw k N = y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy']
  have e2 : (x * fw k N + y) / fw k N = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ fw_pos, Nat.div_eq_of_lt hy', Nat.zero_add]
  have h : (Nat.mul (low N) (ones (fw k N) N)).testBit (x * fw k N + y) = true := by
    rw [testBit_full, e1, e2]
    exact ⟨hy, hx⟩
  rw [← Nat.eq_of_beq_eq_true hP.1.2] at h
  exact testBit_lorRange_iff.mp h

theorem mat_uniq {c c' p : ℕ} (hc : c < k) (hc' : c' < k) (h : (mat k N B c).testBit p = true)
    (h' : (mat k N B c').testBit p = true) : c = c' := by
  simp only [checkPartition, Bool.and_eq_true, allRange_iff] at hP
  have dis {u v : ℕ} (hu : u < k) (hv : v < u) (h1 : (mat k N B u).testBit p = true)
      (h2 : (mat k N B v).testBit p = true) : False := by
    have := congrArg (fun z => Nat.testBit z p) (Nat.eq_of_beq_eq_true (hP.2 u hu v hv))
    simp [Nat.land_eq, Nat.testBit_and, h1, h2, Nat.zero_testBit] at this
  rcases Nat.lt_trichotomy c c' with hl | e | hl
  · exact (dis hc' hl h' h).elim
  · exact e
  · exact (dis hc hl h h').elim

theorem label_spec {x y : ℕ} (hx : x < N) (hy : y < N) :
    label k N B x y < k ∧ ∀ c < k, ((mat k N B c).testBit (x * fw k N + y) = true ↔
      c = label k N B x y) := by
  obtain ⟨c, hc, h⟩ := mat_cover hP hx hy
  have e : label k N B x y = c :=
    findLab_eq hc h fun c' hc' h' => mat_uniq hP hc' hc h' h
  rw [e]
  refine ⟨hc, fun c' hc' => ⟨fun h' => mat_uniq hP hc' hc h' h, ?_⟩⟩
  rintro rfl
  exact h

theorem testBit_rowSet {c x y : ℕ} (hc : c < k) (hx : x < N) :
    (rowSet k N B c x).testBit y = true ↔ y < N ∧ label k N B x y = c := by
  change ((mat k N B c >>> (x * fw k N)) &&& low N).testBit y = true ↔ _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, low_eq, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_iff, and_comm]
  refine and_congr_right fun hy => ?_
  rw [(label_spec hP hx hy).2 c hc, eq_comm]

end

theorem rowSet_lt {k N : ℕ} {B : List (List (List ℕ))} {c x : ℕ} : rowSet k N B c x < 2 ^ N := by
  change (_ &&& low N) < 2 ^ N
  exact Nat.and_lt_two_pow _ (by rw [low_eq]; have := Nat.two_pow_pos N; omega)

section

variable {k N : ℕ} {B : List (List (List ℕ))}

theorem lt_dw {N' : ℕ} (h : N' ≤ N + k) {v : ℕ} (hv : v < 2 ^ N') : v < 2 ^ dw k N :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) h)

theorem lt_fw {N' : ℕ} (h : N' ≤ N + k) {v : ℕ} (hv : v < 2 ^ N') : v < 2 ^ fw k N :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by rw [fw_eq, dw_eq]; omega))

theorem field_lt {b y : ℕ} (hb : b < k) (hy : y < N) : b * N + y < k * N :=
  calc b * N + y < b * N + N := by omega
    _ = (b + 1) * N := by rw [Nat.succ_mul]
    _ ≤ k * N := Nat.mul_le_mul_right _ hb

theorem testBit_nz {X t : ℕ} (hX : ∀ t < k * N, X.testBit (t * fw k N + dw k N) = false)
    (ht : t < k * N) :
    (nz k N X).testBit (t * fw k N + dw k N) =
      decide (∃ j < dw k N, X.testBit (t * fw k N + j) = true) := by
  change ((X + low (dw k N) * ones (fw k N) (k * N)) &&& (ones (fw k N) (k * N) <<< dw k N)).testBit
    _ = _
  rw [fw_eq] at hX ⊢
  rw [ones_eq (Nat.succ_pos _), low_eq, Nat.testBit_and, Nat.testBit_shiftLeft,
    testBit_add_onesR _ hX ht, Nat.add_sub_cancel, testBit_onesR_mul (Nat.succ_pos _)]
  simp [ht]

theorem testBit_V (hP : checkPartition k N B = true) {cv : ℕ → ℕ} {x a b y : ℕ} (hx : x < N)
    (hb : b < k) (hcb : cv b < k) (ha : a < k) (hy : y < N) :
    (nz k N (Nat.land (Nat.mul (rowSet k N B a x) (ones (fw k N) (Nat.mul k N)))
      (blocks k N fun b => mat k N B (cv b)))).testBit ((b * N + y) * fw k N + dw k N) =
      decide (∃ z < N, label k N B x z = a ∧ label k N B y z = cv b) := by
  have hS {t j : ℕ} (hj : j < fw k N) :
      (Nat.mul (rowSet k N B a x) (ones (fw k N) (Nat.mul k N))).testBit (t * fw k N + j) =
        (decide (t < k * N) && (rowSet k N B a x).testBit j) := by
    rw [Nat.mul_eq, Nat.mul_eq, ones_eq fw_pos]
    exact testBit_mul_onesR (lt_fw (by omega) rowSet_lt) _ _ hj
  have hD : dw k N < fw k N := by rw [fw_eq]; omega
  rw [testBit_nz _ (field_lt hb hy), decide_eq_decide]
  · constructor
    · rintro ⟨j, hj, h⟩
      rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true, hS (by omega), testBit_blocks hb hy
        (by omega), Bool.and_eq_true, testBit_rowSet hP ha hx] at h
      obtain ⟨⟨-, hjN, rfl⟩, h⟩ := h
      exact ⟨j, hjN, rfl, ((label_spec hP hy hjN).2 _ hcb).mp h |>.symm⟩
    · rintro ⟨z, hz, rfl, h⟩
      refine ⟨z, by rw [dw_eq]; omega, ?_⟩
      rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true, hS (by rw [fw_eq, dw_eq]; omega),
        testBit_blocks hb hy (by rw [fw_eq, dw_eq]; omega), Bool.and_eq_true,
        testBit_rowSet hP ha hx, decide_eq_true_iff]
      exact ⟨⟨field_lt hb hy, hz, rfl⟩, ((label_spec hP hy hz).2 _ hcb).mpr h.symm⟩
  · intro t _
    rw [Nat.land_eq, Nat.testBit_and, hS hD,
      Nat.testBit_lt_two_pow (lt_dw (by omega) rowSet_lt)]
    simp

theorem testBit_Z (hP : checkPartition k N B = true) {c x p : ℕ} (hc : c < k) (hx : x < N) :
    ((rowSet k N B c x * ones (dw k N) N) &&& ones (fw k N) N).testBit p = true ↔
      ∃ q < N, p = q * fw k N ∧ label k N B x q = c := by
  rw [Nat.testBit_and, Bool.and_eq_true, ones_eq fw_pos, testBit_onesR_iff fw_pos,
    ones_eq (by rw [dw_eq]; omega)]
  constructor
  · rintro ⟨h, h0, hq⟩
    have e : p = p / fw k N * fw k N := by
      have := Nat.div_add_mod p (fw k N)
      rw [h0, Nat.add_zero, Nat.mul_comm] at this
      exact this.symm
    generalize p / fw k N = q at e hq
    subst e
    refine ⟨q, hq, rfl, ?_⟩
    rw [fw_eq, Nat.mul_succ, testBit_mul_onesR (lt_dw (by omega) rowSet_lt) _ _
      (by rw [dw_eq]; omega), Bool.and_eq_true, testBit_rowSet hP hc hx] at h
    exact h.2.2
  · rintro ⟨q, hq, rfl, hl⟩
    refine ⟨?_, by rw [Nat.mul_mod_left], by rw [Nat.mul_div_cancel _ fw_pos]; exact hq⟩
    rw [fw_eq, Nat.mul_succ, testBit_mul_onesR (lt_dw (by omega) rowSet_lt) _ _
      (by rw [dw_eq]; omega), Bool.and_eq_true, testBit_rowSet hP hc hx]
    exact ⟨decide_eq_true hq, hq, hl⟩

theorem testBit_oneHot (hP : checkPartition k N B = true) {x y j : ℕ} (hx : x < N)
    (hy : y < N) (hj : j < fw k N) :
    (oneHot k N B x).testBit (y * fw k N + j) = true ↔ j < k ∧ label k N B x y = j := by
  change (lorRange k fun c =>
    ((rowSet k N B c x * ones (dw k N) N) &&& ones (fw k N) N) <<< c).testBit _ = true ↔ _
  rw [testBit_lorRange_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, testBit_Z hP hc hx] at h
    obtain ⟨hle, q, hq, e, hlc⟩ := h
    have hcw : c < fw k N := by rw [fw_eq, dw_eq]; omega
    obtain ⟨h1, h2⟩ := pos_eq hj hcw (show y * fw k N + j = q * fw k N + c by omega)
    subst h1 h2
    exact ⟨hc, hlc⟩
  · rintro ⟨hjk, rfl⟩
    refine ⟨_, hjk, ?_⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, testBit_Z hP hjk hx]
    exact ⟨by omega, y, hy, by omega, rfl⟩

theorem testBit_E (hP : checkPartition k N B = true) {f : ℕ → ℕ → Bool} {x b y : ℕ}
    (hx : x < N) (hb : b < k) (hy : y < N) :
    (nz k N (Nat.land (blocks k N fun _ => oneHot k N B x)
      (blocks k N fun b => Nat.mul (bits (f b) k) (ones (fw k N) N)))).testBit
      ((b * N + y) * fw k N + dw k N) = f b (label k N B x y) := by
  have hC {b' t j : ℕ} (hj : j < fw k N) :
      (Nat.mul (bits (f b') k) (ones (fw k N) N)).testBit (t * fw k N + j) =
        (decide (t < N) && (decide (j < k) && f b' j)) := by
    rw [Nat.mul_eq, ones_eq fw_pos, testBit_mul_onesR (lt_fw (by omega) (bits_lt _ _)) _ _ hj,
      testBit_bits]
  have hD : dw k N < fw k N := by rw [fw_eq]; omega
  have hl := (label_spec hP hx hy).1
  rw [testBit_nz _ (field_lt hb hy)]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj, h⟩
      rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true, testBit_blocks hb hy (by omega),
        testBit_blocks hb hy (by omega), testBit_oneHot hP hx hy (by omega), hC (by omega)] at h
      obtain ⟨⟨-, rfl⟩, h⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_iff] at h
      exact h.2.2
    · intro h
      refine ⟨label k N B x y, by rw [dw_eq]; omega, ?_⟩
      rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true,
        testBit_blocks hb hy (by rw [fw_eq, dw_eq]; omega),
        testBit_blocks hb hy (by rw [fw_eq, dw_eq]; omega),
        testBit_oneHot hP hx hy (by rw [fw_eq, dw_eq]; omega), hC (by rw [fw_eq, dw_eq]; omega)]
      simp [hl, hy, h]
  · intro t ht
    rw [Nat.land_eq, Nat.testBit_and, testBit_blocks' ht hD, testBit_blocks' ht hD, hC hD]
    simp [show ¬ dw k N < k by rw [dw_eq]; omega]

end

/-! ### The representation -/

section

variable {C : CycleCode} {N : ℕ} {B : List (List (List ℕ))}

theorem checkRow_spec (hC : C.Lawful) (hP : checkPartition C.k N B = true) {x : ℕ} (hx : x < N)
    (h : checkRow C N B x = true) {a b y : ℕ} (ha : a < C.k) (hb : b < C.k) (hy : y < N) :
    (∃ z < N, label C.k N B x z = a ∧ label C.k N B y z = C.conv b) ↔
      C.cyc a b (label C.k N B x y) = true := by
  rw [checkRow, force_eq, force_eq, allRange_iff] at h
  have e := congrArg (fun v => Nat.testBit v ((b * N + y) * fw C.k N + dw C.k N))
    (Nat.eq_of_beq_eq_true (h a ha))
  rw [testBit_V hP hx hb (hC.conv_lt hb) ha hy, testBit_E (f := fun b c => C.cyc a b c) hP hx hb
    hy] at e
  rw [← e, decide_eq_true_iff]

/-- The network given by a table that passes the checks. -/
noncomputable def repOfCheck (hC : C.Lawful) (hP : checkPartition C.k N B = true)
    (hR : ∀ x < N, checkRow C N B x = true) : C.Rep (Fin N) :=
  have spec {x y : ℕ} (hx : x < N) (hy : y < N) := label_spec hP hx hy
  have zero {x y : ℕ} (hx : x < N) (hy : y < N) : label C.k N B x y = 0 ↔ x = y := by
    rw [eq_comm, ← (spec hx hy).2 0 hC.pos, testBit_mat_zero hx hy, decide_eq_true_iff]
  have symm {y z : ℕ} (hy : y < N) (hz : z < N) :
      label C.k N B z y = C.conv (label C.k N B y z) := by
    have hl := (spec hy hz).1
    have := (checkRow_spec hC hP hz (hR z hz) hC.pos (hC.conv_lt hl) hy).mp
      ⟨z, hz, (zero hz hz).mpr rfl, (hC.conv_conv hl).symm⟩
    exact (hC.cyc_zero_left (hC.conv_lt hl) (spec hz hy).1).mp this
  { L x y := label C.k N B x y
    lt x y := (spec x.isLt y.isLt).1
    eq_zero_iff x y := (zero x.isLt y.isLt).trans Fin.val_inj
    cyc x y z :=
      (checkRow_spec hC hP x.isLt (hR x x.isLt) (spec x.isLt z.isLt).1 (spec z.isLt y.isLt).1
        y.isLt).mp ⟨z, z.isLt, rfl, symm z.isLt y.isLt⟩
    wit x y a b ha hb hc := by
      obtain ⟨z, hz, h₁, h₂⟩ :=
        (checkRow_spec hC hP x.isLt (hR x x.isLt) ha hb y.isLt).mpr hc
      refine ⟨⟨z, hz⟩, h₁, ?_⟩
      change label C.k N B z y = b
      rw [symm y.isLt hz, h₂, hC.conv_conv hb] }

end

/-- The code with the atoms and converses of `IntegralAtom.cycleCode` for the type `⟨1, s, n⟩`
and the cycles `M`. -/
def tableCode (s n M : ℕ) : CycleCode := ⟨1 + s + 2 * n, IntegralAtom.convCode s, M⟩

end FastTable

namespace IntegralAtom

open FastTable

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a table of atoms on
`N` points, given by the matrices `B` of its diversity atoms, that passes
`FastTable.checkPartition` and whose rows pass `FastTable.checkRow`, where `M` is the mask of the
cycles of `ofCycles g`. -/
theorem representable_of_fastTable {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (M N : ℕ) (B : List (List (List ℕ))) (hM : Nat.beq (cycleCode g).mask M = true)
    (hP : checkPartition (1 + s + 2 * n) N B = true) (hR : Covered (tableCode s n M) N B 0 N) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have e : cycleCode g = tableCode s n M := by
    rw [← Nat.eq_of_beq_eq_true hM]
    rfl
  have hC : (tableCode s n M).Lawful := e ▸ (cycleCodeSound g).lawful
  refine (cycleCodeSound g).representable_iff.mpr
    ⟨Fin N, ⟨⟨0, pos_of_checkPartition hP⟩⟩, ⟨?_⟩⟩
  rw [e]
  exact repOfCheck hC hP fun x hx => hR x (Nat.zero_le x) hx

end IntegralAtom

end Cslib.RelationAlgebra
