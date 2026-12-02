/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Refinement
public import Solution.Cert.Prim
import Mathlib.Tactic.Ring

/-!
# Fast checks of refinements and local strategies

`IntegralAtom.representable_of_refinement` checks a refinement with `CycleCode.checkQuotient` and
`CycleCode.checkStrategy`, which are written for readability; their kernel evaluation takes
minutes and gigabytes for refinements with seven or more atoms. This file checks the same
certificates by a computation that the kernel evaluates quickly:
`IntegralAtom.representable_of_fastRefinement` and `IntegralAtom.representable_of_fastStrategy`
have the conclusions of `IntegralAtom.representable_of_refinement` and
`IntegralAtom.representable_of_strategy`. Their soundness reuses
`CycleCode.exists_rep_of_isStrategy`: the check implies `CycleCode.IsStrategy`.

* The refinement is given directly as a code: the number of atoms `k`, the list `cv` of the
  converses, and the mask `M` of its cycles (bit `(a * k + b) * k + c` for the cycle `(a, b, c)`).
  It need not be associative, only lawful in the sense of `CycleCode.Lawful`, which
  `checkLawful` decides, so no atom structure of the refinement is elaborated or checked.
* The strategy is given by rows: `T[c][a * k + b]` is the row of the pair `(a, b)` on an edge
  labelled `c`, the number with the base `2 ^ 64` digits of the list (`words`), whose base 16
  digit `p * k + q` is the label `σ c a b p q`. Rows of pairs that are not defects are `[]`.
* The check of the strategy is split by the label `c`: `checkPart` checks the rows of `T[c]`.
  For a refinement each part is meant to be a separate theorem, a separate `decide +kernel`, so
  that the kernel drops its cache between them; `allLt_succ` and `allLt_zero` assemble them.
* For a defect `(a, b)` of `c` and a side `(p, q)` with label `s`, the condition on all other
  sides `(p', q')` and all atoms `r ≠ 0` (a cycle `(s, r, σ c a b p' q')` whenever `(p, r, p')` and
  `(r, q', q)` are cycles) is one comparison of three numbers with a block of `16 * k * k` bits
  for each `r`, and in it a field of 16 bits for each `(p', q')`: the labels of the row, one-hot
  (`onehot`); the labels `s'` without a cycle `(s, r, s')` (`repNot`, which depends only on `s`);
  and the pairs `(p', q')` with the two cycles (`pset`, which does not depend on the row). The
  kernel caches the last two between the rows, since `force` makes their arguments literals.
* The loops are written with recursors and the functions on natural numbers that the kernel
  computes natively.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace FastRef

open RACert CycleCode

/-! ### Primitives -/

/-- `∀ x ∈ l, f x`, by recursion on the list, with short-circuiting. -/
noncomputable def allL {α : Type} (l : List α) (f : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) false ih (f x)) l

theorem allL_iff {α : Type} {l : List α} {f : α → Bool} :
    allL l f = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp [allL]
  | cons x l ih =>
    change Bool.rec (motive := fun _ => Bool) false (allL l f) (f x) = true ↔ _
    rw [List.forall_mem_cons, ← ih]
    cases f x <;> simp

/-- `∃ i < k, f i`, with short-circuiting. -/
noncomputable def anyRange (k : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun i ih => Bool.rec (motive := fun _ => Bool) ih true (f i)) k

theorem anyRange_iff {k : ℕ} {f : ℕ → Bool} : anyRange k f = true ↔ ∃ i < k, f i = true := by
  induction k with
  | zero => simp [anyRange]
  | succ k ih =>
    change Bool.rec (motive := fun _ => Bool) (anyRange k f) true (f k) = true ↔ _
    constructor
    · intro h
      cases hk : f k
      · rw [hk] at h
        obtain ⟨i, hi, h⟩ := ih.mp h
        exact ⟨i, by omega, h⟩
      · exact ⟨k, by omega, hk⟩
    · rintro ⟨i, hi, h⟩
      cases hk : f k
      · have : i ≠ k := fun e => by rw [e, hk] at h; exact Bool.false_ne_true h
        exact ih.mpr ⟨i, by omega, h⟩
      · rfl

/-- Bit `i` of `M`. -/
def bit (M i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight M i) 1) 1

theorem bit_eq (M i : ℕ) : bit M i = M.testBit i := by
  have e : M.testBit i = (M >>> i).testBit 0 := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [e, Nat.testBit_zero]
  change Nat.beq ((M >>> i) &&& 1) 1 = _
  rw [Nat.and_one_is_mod, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

/-- The bits `s` to `s + w - 1` of `M`, where `F = 2 ^ w - 1`. -/
def field (M s F : ℕ) : ℕ := Nat.land (Nat.shiftRight M s) F

theorem testBit_field {M s w j : ℕ} :
    (field M s (2 ^ w - 1)).testBit j = (decide (j < w) && M.testBit (s + j)) := by
  change ((M >>> s) &&& (2 ^ w - 1)).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_comm]

/-- The number with the base `2 ^ 64` digits `l`, least significant first; numbers too long for a
line of the source are written so. -/
noncomputable def words (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ acc => Nat.lor x (Nat.shiftLeft acc 64)) l

/-- The base 16 digit `i` of `X`, where `i` is given as `4 * i`. -/
def dig (X i4 : ℕ) : ℕ := Nat.land (Nat.shiftRight X i4) 15

theorem testBit_land (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

/-- `land x y = x`: the bits of `x` are bits of `y`. -/
theorem testBit_of_land_eq {x y : ℕ} (h : Nat.beq (Nat.land x y) x = true) {i : ℕ}
    (hi : x.testBit i = true) : y.testBit i = true := by
  have h' : x &&& y = x := Nat.eq_of_beq_eq_true h
  have := congrArg (fun z => z.testBit i) h'
  simp only [Nat.testBit_and, hi, Bool.true_and] at this
  exact this

/-! ### The refinement as a code -/

/-- The code with `k` atoms, converses `cv` and cycles `M`. -/
noncomputable def code (k : ℕ) (cv : List ℕ) (M : ℕ) : CycleCode := ⟨k, fun x => nth 0 cv x, M⟩

theorem code_cyc {k : ℕ} {cv : List ℕ} {M a b c : ℕ} :
    (code k cv M).cyc a b c = bit M (Nat.add (Nat.mul (Nat.add (Nat.mul a k) b) k) c) := by
  rw [bit_eq]
  rfl

/-- Check that the code is lawful (`CycleCode.Lawful`). -/
noncomputable def checkLawful (k : ℕ) (cv : List ℕ) (M : ℕ) : Bool :=
  Nat.ble 1 k &&
  allRange k fun a =>
    Nat.ble (Nat.succ (nth 0 cv a)) k && Nat.beq (nth 0 cv (nth 0 cv a)) a &&
    allRange k fun c =>
      (bit M (Nat.add (Nat.mul (Nat.mul a k) k) c) == Nat.beq c a) &&
      (bit M (Nat.add (Nat.mul a k) c) == Nat.beq c a) &&
      (bit M (Nat.mul (Nat.add (Nat.mul a k) c) k) == Nat.beq c (nth 0 cv a)) &&
      allRange k fun b =>
        imp (bit M (Nat.add (Nat.mul (Nat.add (Nat.mul a k) b) k) c))
          (bit M (Nat.add (Nat.mul (Nat.add (Nat.mul (nth 0 cv a) k) c) k) b) &&
            bit M (Nat.add (Nat.mul (Nat.add (Nat.mul (nth 0 cv b) k) (nth 0 cv a)) k)
              (nth 0 cv c)))

theorem lawful_of_checkLawful {k : ℕ} {cv : List ℕ} {M : ℕ} (h : checkLawful k cv M = true) :
    (code k cv M).Lawful := by
  simp only [checkLawful, Bool.and_eq_true, allRange_iff, beq_iff_eq, Nat.ble_eq,
    Nat.beq_eq] at h
  obtain ⟨hk, h⟩ := h
  have e1 (a c : ℕ) : bit M (Nat.add (Nat.mul (Nat.mul a k) k) c) =
      (code k cv M).cyc a 0 c := by
    rw [code_cyc]; simp [Nat.add_eq, Nat.mul_eq]
  have e2 (a c : ℕ) : bit M (Nat.add (Nat.mul a k) c) = (code k cv M).cyc 0 a c := by
    rw [code_cyc]; simp [Nat.add_eq, Nat.mul_eq]
  have e3 (a c : ℕ) : bit M (Nat.mul (Nat.add (Nat.mul a k) c) k) = (code k cv M).cyc a c 0 := by
    rw [code_cyc]; simp [Nat.add_eq, Nat.mul_eq]
  have hb {x : Bool} {u v : ℕ} (hxy : x = Nat.beq u v) : x = true ↔ u = v := by
    rw [hxy, Nat.beq_eq]
  refine ⟨hk, fun ha => (h _ ha).1.1, fun ha => (h _ ha).1.2, fun ha hc => ?_, fun hb' hc => ?_,
    fun ha hb' => ?_, fun ha hb' hc hcyc => ?_, fun ha hb' hc hcyc => ?_⟩
  · have := (((h _ ha).2 _ hc).1.1.1)
    rw [e1] at this
    exact hb this
  · have := (((h _ hb').2 _ hc).1.1.2)
    rw [e2] at this
    exact hb this
  · have := (((h _ ha).2 _ hb').1.2)
    rw [e3] at this
    exact hb this
  · have := (((h _ ha).2 _ hc).2 _ hb')
    rw [imp_eq_true, Bool.and_eq_true] at this
    rw [code_cyc] at hcyc ⊢
    exact ((this hcyc).1)
  · have := (((h _ ha).2 _ hc).2 _ hb')
    rw [imp_eq_true, Bool.and_eq_true] at this
    rw [code_cyc] at hcyc ⊢
    exact ((this hcyc).2)

/-! ### The quotient map -/

/-- Check that `π` (given by its list of values) maps the atoms of the code `(k, cv, M)` onto the
atoms of `C` so that networks become networks; the same condition as `CycleCode.checkQuotient`. -/
noncomputable def checkQuot (k : ℕ) (M : ℕ) (C : CycleCode) (π : List ℕ) : Bool :=
  (allRange k fun p =>
    Nat.ble (Nat.succ (nth 0 π p)) C.k && (Nat.beq (nth 0 π p) 0 == Nat.beq p 0) &&
      allRange k fun q => allRange k fun r =>
        imp (bit M (Nat.add (Nat.mul (Nat.add (Nat.mul p k) q) k) r))
          (C.cyc (nth 0 π p) (nth 0 π q) (nth 0 π r))) &&
  allRange C.k fun a => allRange C.k fun b => allRange k fun r =>
    imp (C.cyc a b (nth 0 π r)) <|
      anyRange k fun p => Nat.beq (nth 0 π p) a && anyRange k fun q =>
        Nat.beq (nth 0 π q) b && bit M (Nat.add (Nat.mul (Nat.add (Nat.mul p k) q) k) r)

/-- Relabelling a network along a map that passes `checkQuot`. -/
noncomputable def mapRep {k : ℕ} {cv : List ℕ} {M : ℕ} {C : CycleCode} {π : List ℕ} {X : Type*}
    (R : (code k cv M).Rep X) (h : checkQuot k M C π = true) : C.Rep X :=
  have hk : (code k cv M).k = k := rfl
  have h' := h
  have h₁ (p : ℕ) (hp : p < k) : nth 0 π p < C.k ∧ (nth 0 π p = 0 ↔ p = 0) ∧
      ∀ q < k, ∀ r < k, (code k cv M).cyc p q r = true →
        C.cyc (nth 0 π p) (nth 0 π q) (nth 0 π r) = true := by
    simp only [checkQuot, Bool.and_eq_true, allRange_iff, imp_eq_true, Nat.ble_eq,
      beq_iff_eq] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩⟩ := And.intro (h'.1 p hp) trivial
    refine ⟨h1, ?_, fun q hq r hr hc => h3 q hq r hr ?_⟩
    · rw [← Nat.beq_eq, ← Nat.beq_eq (x := p), h2]
    · rw [code_cyc] at hc; exact hc
  have h₂ (a b r : ℕ) (ha : a < C.k) (hb : b < C.k) (hr : r < k)
      (hc : C.cyc a b (nth 0 π r) = true) :
      ∃ p < k, ∃ q < k, nth 0 π p = a ∧ nth 0 π q = b ∧ (code k cv M).cyc p q r = true := by
    simp only [checkQuot, Bool.and_eq_true, allRange_iff, imp_eq_true, anyRange_iff,
      Nat.beq_eq] at h'
    obtain ⟨p, hp, hpa, q, hq, hqb, hpq⟩ := h'.2 a ha b hb r hr hc
    exact ⟨p, hp, q, hq, hpa, hqb, by rw [code_cyc]; exact hpq⟩
  { L x y := nth 0 π (R.L x y)
    lt x y := (h₁ _ (R.lt x y)).1
    eq_zero_iff x y := (h₁ _ (R.lt x y)).2.1.trans (R.eq_zero_iff x y)
    cyc x y z := (h₁ _ (R.lt x z)).2.2 _ (R.lt z y) _ (R.lt x y) (R.cyc x y z)
    wit x y a b ha hb hc := by
      obtain ⟨p, hp, q, hq, rfl, rfl, h⟩ := h₂ a b _ ha hb (R.lt x y) hc
      obtain ⟨z, rfl, rfl⟩ := R.wit x y p q hp hq h
      exact ⟨z, rfl, rfl⟩ }

/-! ### The strategy -/

/-- `f r`, with `r` first reduced to a literal, so that the kernel's cache recognises the terms
built from it. -/
noncomputable def force {γ : Type} (r : ℕ) (f : ℕ → γ) : γ :=
  Nat.rec (motive := fun _ => γ) (f 0) (fun n _ => f n) (Nat.add r 1)

theorem force_eq {γ : Type} (r : ℕ) (f : ℕ → γ) : force r f = f r := rfl

/-- The bitwise or of `f x` over the list. -/
noncomputable def lorL {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ acc => Nat.lor (f x) acc) l

theorem testBit_lorL {α : Type} {l : List α} {f : α → ℕ} {x : α} (hx : x ∈ l) {i : ℕ}
    (h : (f x).testBit i = true) : (lorL l f).testBit i = true := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    change (f y ||| lorL l f).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl h
    · exact Or.inr (ih hx)

/-- `W` (below `2 ^ 16`) in each of the `n` fields of 16 bits. -/
noncomputable def spread (W n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.lor acc (Nat.shiftLeft W (Nat.mul 16 i))) n

theorem testBit_spread {W : ℕ} (hW : W < 2 ^ 16) (n : ℕ) {i j : ℕ} (hj : j < 16) :
    (spread W n).testBit (16 * i + j) = (decide (i < n) && W.testBit j) := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    change ((spread W n) ||| (W <<< (16 * n))).testBit (16 * i + j) = _
    rw [Nat.testBit_or, ih, Nat.testBit_shiftLeft]
    rcases Nat.lt_trichotomy i n with h | rfl | h
    · have h1 : ¬ (16 * i + j ≥ 16 * n) := by omega
      simp [h, h1, show i < n + 1 by omega]
    · simp
    · have h1 : ¬ i < n := by omega
      have h2 : ¬ i < n + 1 := by omega
      have h3 : W.testBit (16 * i + j - 16 * n) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hW (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h1, h2, h3]

/-- The bitwise or of `f i` over `i < n`. -/
noncomputable def lorRange (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.lor (f i) acc) n

theorem testBit_lorRange {n : ℕ} {f : ℕ → ℕ} {i : ℕ} (hi : i < n) {b : ℕ}
    (h : (f i).testBit b = true) : (lorRange n f).testBit b = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n ||| lorRange n f).testBit b = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inr (ih hi)
    · exact Or.inl h

/-- The blocks `f j` (cut to `L` bits, `F = 2 ^ L - 1`) for `j < n`, block `j` at bit `L * j`. -/
noncomputable def cat (L F : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun j acc => Nat.lor acc (Nat.shiftLeft (Nat.land (f j) F) (Nat.mul L j))) n

theorem testBit_cat {L F : ℕ} (hF : F = 2 ^ L - 1) (f : ℕ → ℕ) (n : ℕ) {j b : ℕ} (hb : b < L) :
    (cat L F f n).testBit (L * j + b) = (decide (j < n) && (f j).testBit b) := by
  subst hF
  induction n with
  | zero => simp [cat]
  | succ n ih =>
    change ((cat L (2 ^ L - 1) f n) ||| ((f n &&& (2 ^ L - 1)) <<< (L * n))).testBit (L * j + b)
      = _
    rw [Nat.testBit_or, ih, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    rcases Nat.lt_trichotomy j n with h | rfl | h
    · have h1 : ¬ (L * j + b ≥ L * n) := by
        have : L * (j + 1) ≤ L * n := Nat.mul_le_mul_left L h
        rw [Nat.mul_succ] at this
        omega
      simp [h, h1, show j < n + 1 by omega]
    · simp [hb]
    · have h1 : ¬ j < n := by omega
      have h2 : ¬ j < n + 1 := by omega
      have h3 : ¬ (L * j + b - L * n < L) := by
        have : L * (n + 1) ≤ L * j := Nat.mul_le_mul_left L h
        rw [Nat.mul_succ] at this
        omega
      simp [h1, h2, h3]

/-- The number of bits of a row in fields of 16 bits, `16 * k * k`. -/
noncomputable def rowBits (k : ℕ) : ℕ := Nat.mul 16 (Nat.mul k k)

/-- `2 ^ rowBits k - 1`. -/
noncomputable def rowMask (k : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 (rowBits k)) 1

theorem rowMask_eq (k : ℕ) : rowMask k = 2 ^ rowBits k - 1 := by
  simp [rowMask, Nat.sub_eq, Nat.shiftLeft_eq]

/-- A pair `(p, q)` of diversity atoms, with the numbers that the loops need. -/
structure Side where
  /-- The first atom. -/
  p : ℕ
  /-- The second atom. -/
  q : ℕ
  /-- `4 * (p * k + q)`, the position of `(p, q)` in a row of base 16 digits. -/
  pos : ℕ
  /-- `16 * (p * k + q)`, the position of `(p, q)` in a row of fields of 16 bits. -/
  pos16 : ℕ
  /-- `k * q`. -/
  kq : ℕ
  /-- `k * conv q`. -/
  kcq : ℕ
  /-- `k * k * p`. -/
  kkp : ℕ
  /-- `k * k * q`. -/
  kkq : ℕ

/-- The side `(p, q)`. -/
noncomputable def mkSide (k : ℕ) (cv : List ℕ) (p q : ℕ) : Side :=
  ⟨p, q, Nat.mul 4 (Nat.add (Nat.mul p k) q), Nat.mul 16 (Nat.add (Nat.mul p k) q), Nat.mul k q,
    Nat.mul k (nth 0 cv q), Nat.mul (Nat.mul k k) p, Nat.mul (Nat.mul k k) q⟩

/-- The pairs `(p, q)` of diversity atoms with `c ≤ p ; q`. -/
noncomputable def sides (k : ℕ) (cv : List ℕ) (M c : ℕ) : List Side :=
  (List.range k).flatMap fun p => (List.range k).filterMap fun q =>
    if 0 < p ∧ 0 < q ∧ bit M (Nat.add (Nat.mul (Nat.add (Nat.mul p k) q) k) c) = true then
      some (mkSide k cv p q) else none

theorem mem_sides {k : ℕ} {cv : List ℕ} {M c : ℕ} {x : Side} :
    x ∈ sides k cv M c ↔ ∃ p q, (p < k ∧ q < k ∧ (0 < p ∧ 0 < q ∧
      bit M (Nat.add (Nat.mul (Nat.add (Nat.mul p k) q) k) c) = true)) ∧ mkSide k cv p q = x := by
  simp only [sides, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨p, hp, q, hq, h, rfl⟩
    exact ⟨p, q, ⟨hp, hq, h⟩, rfl⟩
  · rintro ⟨p, q, ⟨hp, hq, h⟩, rfl⟩
    exact ⟨p, hp, q, hq, h, rfl⟩

/-- The row `X` (base 16 digits) on the sides other than `ab`, one-hot in fields of 16 bits: bit
`16 * i + σ` is set for the side at position `i` with label `σ`. -/
noncomputable def onehot (X : ℕ) (S : List Side) (ab : Side) : ℕ :=
  lorL S fun x => Bool.rec (motive := fun _ => ℕ) (Nat.shiftLeft 1 (Nat.add x.pos16 (dig X x.pos)))
    0 (Nat.beq x.pos ab.pos)

/-- The atoms `q'` with a cycle `(r, q', q)`, for `r = j + 1`, as full fields of 16 bits. -/
noncomputable def sb (k M q j : ℕ) : ℕ :=
  lorRange k fun q' => Bool.rec (motive := fun _ => ℕ) 0 (Nat.shiftLeft 65535 (Nat.mul 16 q'))
    (bit M (Nat.add (Nat.add (Nat.mul (Nat.mul k k) (Nat.succ j)) (Nat.mul k q')) q))

/-- The pairs `(p', q')` with cycles `(p, r, p')` and `(r, q', q)`, for `r = j + 1`, as full
fields of 16 bits at position `p' * k + q'`. -/
noncomputable def pset (k M : ℕ) (pq : Side) (j : ℕ) : ℕ :=
  lorRange k fun p' => Bool.rec (motive := fun _ => ℕ) 0
    (Nat.shiftLeft (sb k M pq.q j) (Nat.mul (Nat.mul 16 k) p'))
    (bit M (Nat.add (Nat.add pq.kkp (Nat.mul k (Nat.succ j))) p'))

/-- The atoms `s'` without a cycle `(s, r, s')`, for `r = j + 1`, in each of `k * k` fields of 16
bits. -/
noncomputable def repNot (k M s j : ℕ) : ℕ :=
  spread (Nat.land (Nat.xor (Nat.shiftRight M (Nat.add (Nat.mul (Nat.mul k k) s)
    (Nat.mul k (Nat.succ j)))) 65535) 65535) (Nat.mul k k)

/-- Check the rows `rows` of the strategy for the edges labelled `c`, whose sides are `S`. For
every defect `(a, b)` and side `(p, q) ≠ (a, b)` with `s = σ c a b p q`: `0 < s < k`,
`(a, s, p)` and `(b, conv q, s)` are cycles, and for every atom `r ≠ 0`, every side
`(p', q') ≠ (a, b)` with cycles `(p, r, p')` and `(r, q', q)` has a cycle `(s, r, σ c a b p' q')`;
the last condition is checked for all `(p', q')` and `r` at once: block `r - 1` of the numbers
compared holds the fields of the sides, in `16 * k * k` bits. -/
noncomputable def checkRows (k M : ℕ) (rows : List (List ℕ)) (S : List Side) : Bool :=
  allL S fun ab =>
    force (words (nth [] rows (Nat.add (Nat.mul ab.p k) ab.q))) fun X =>
    force (cat (rowBits k) (rowMask k) (fun _ => onehot X S ab) (Nat.sub k 1)) fun X1 =>
    allL S fun pq =>
      Bool.rec (motive := fun _ => Bool)
        (force (dig X pq.pos) fun s =>
          Nat.ble 1 s && Nat.ble (Nat.succ s) k &&
          bit M (Nat.add (Nat.add ab.kkp (Nat.mul k s)) pq.p) &&
          bit M (Nat.add (Nat.add ab.kkq pq.kcq) s) &&
          Nat.beq (Nat.land
            (Nat.land X1 (cat (rowBits k) (rowMask k) (fun j => repNot k M s j) (Nat.sub k 1)))
            (cat (rowBits k) (rowMask k) (fun j => pset k M pq j) (Nat.sub k 1))) 0)
        true (Nat.beq pq.pos ab.pos)

/-- The check of part `c` of the strategy given by the rows `rows`. -/
noncomputable def checkPart (k : ℕ) (cv : List ℕ) (M : ℕ) (rows : List (List ℕ)) (c : ℕ) :
    Bool :=
  checkRows k M rows (sides k cv M c)

/-- The strategy given by the table `T`. -/
noncomputable def sigmaT (k : ℕ) (T : List (List (List ℕ))) (c a b p q : ℕ) : ℕ :=
  dig (words (nth [] (nth [] T c) (Nat.add (Nat.mul a k) b))) (Nat.mul 4 (Nat.add (Nat.mul p k) q))

theorem pos_inj {k p q a b : ℕ} (hq : q < k) (hb : b < k)
    (h : Nat.mul 4 (Nat.add (Nat.mul p k) q) = Nat.mul 4 (Nat.add (Nat.mul a k) b)) :
    p = a ∧ q = b := by
  simp only [Nat.mul_eq, Nat.add_eq] at h
  have h' : p * k + q = a * k + b := by omega
  have e1 : (p * k + q) / k = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, Nat.zero_add]
  have e2 : (a * k + b) / k = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have hp : p = a := by rw [← e1, ← e2, h']
  subst hp
  exact ⟨rfl, by omega⟩

theorem testBit_xor' (x y i : ℕ) : (Nat.xor x y).testBit i = (x.testBit i ^^ y.testBit i) :=
  Nat.testBit_xor x y i

theorem testBit_shiftRight' (x s i : ℕ) : (Nat.shiftRight x s).testBit i = x.testBit (s + i) :=
  Nat.testBit_shiftRight x

theorem t65535 {j : ℕ} (hj : j < 16) : (65535 : ℕ).testBit j = true := by
  rw [show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simpa using hj

theorem hpos16 {k : ℕ} {cv : List ℕ} (p q : ℕ) :
    (mkSide k cv p q).pos16 = 16 * (p * k + q) := by
  simp only [mkSide, Nat.add_eq, Nat.mul_eq]

theorem dig_lt (X i : ℕ) : dig X i < 16 :=
  Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)

theorem isStrategy_of_checkPart {k : ℕ} {cv : List ℕ} {M : ℕ} {T : List (List (List ℕ))}
    (h : ∀ c < k, checkPart k cv M (nth [] T c) c = true) :
    (code k cv M).IsStrategy (sigmaT k T) := by
  have hk : (code k cv M).k = k := rfl
  have hconv (x : ℕ) : (code k cv M).conv x = nth 0 cv x := rfl
  have hcyc (a b c : ℕ) : (code k cv M).cyc a b c = M.testBit ((a * k + b) * k + c) := by
    rw [code_cyc, bit_eq]; rfl
  -- unpack the check for a defect and a side
  have key {c a b p q : ℕ} (hd : (code k cv M).IsDefect c a b)
      (hs : (code k cv M).IsSide c a b p q) :
      (1 ≤ sigmaT k T c a b p q ∧ sigmaT k T c a b p q < k ∧
        (code k cv M).cyc a (sigmaT k T c a b p q) p = true ∧
        (code k cv M).cyc b ((code k cv M).conv q) (sigmaT k T c a b p q) = true) ∧
      ∀ p' q', (code k cv M).IsSide c a b p' q' → ∀ r, 0 < r → r < k →
        (code k cv M).cyc p r p' = true → (code k cv M).cyc r q' q = true →
        sigmaT k T c a b p' q' < 16 →
        (code k cv M).cyc (sigmaT k T c a b p q) r (sigmaT k T c a b p' q') = true := by
    obtain ⟨hc, ha0, ha, hb0, hb, hab⟩ := hd
    obtain ⟨hp0, hp, hq0, hq, hpq, hne⟩ := hs
    rw [hk] at hc ha hb hp hq
    have hpart := h c hc
    rw [checkPart, checkRows, allL_iff] at hpart
    have memS {x y : ℕ} (hx0 : 0 < x) (hx : x < k) (hy0 : 0 < y) (hy : y < k)
        (hxy : (code k cv M).cyc x y c = true) : mkSide k cv x y ∈ sides k cv M c :=
      mem_sides.mpr ⟨x, y, ⟨hx, hy, hx0, hy0, by rw [code_cyc] at hxy; exact hxy⟩, rfl⟩
    have hrow := hpart _ (memS ha0 ha hb0 hb hab)
    simp only [force_eq] at hrow
    rw [allL_iff] at hrow
    have hside := hrow _ (memS hp0 hp hq0 hq hpq)
    have hne' : Nat.beq (mkSide k cv p q).pos (mkSide k cv a b).pos = false := by
      rw [Bool.eq_false_iff]
      intro he
      exact hne (pos_inj hq hb (Nat.eq_of_beq_eq_true he))
    rw [hne'] at hside
    simp only [Bool.and_eq_true, Nat.ble_eq] at hside
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hside
    refine ⟨⟨h1, h2, ?_, ?_⟩, ?_⟩
    · rw [hcyc, ← bit_eq]
      convert h3 using 2
      simp only [mkSide, sigmaT, Nat.add_eq, Nat.mul_eq]
      ring
    · rw [hcyc, ← bit_eq, hconv]
      convert h4 using 2
      simp only [mkSide, sigmaT, Nat.add_eq, Nat.mul_eq]
      ring
    · intro p' q' hs' r hr0 hr hc1 hc2 h16
      obtain ⟨hp0', hp', hq0', hq', hpq', hne2⟩ := hs'
      rw [hk] at hp' hq'
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      have hz := Nat.eq_of_beq_eq_true h5
      have hj : j < Nat.sub k 1 := by rw [Nat.sub_eq]; omega
      set X := words (nth [] (nth [] T c)
        (Nat.add (Nat.mul (mkSide k cv a b).p k) (mkSide k cv a b).q))
      set σ' := sigmaT k T c a b p' q'
      have hσ' : dig X (mkSide k cv p' q').pos = σ' := by
        simp only [X, σ', sigmaT, mkSide]
      -- the bit of the side `(p', q')` with its label
      have hbit : (mkSide k cv p' q').pos16 + σ' = 16 * (p' * k + q') + σ' := by
        simp only [mkSide, Nat.add_eq, Nat.mul_eq]
      have hne2' : Nat.beq (mkSide k cv p' q').pos (mkSide k cv a b).pos = false := by
        rw [Bool.eq_false_iff]
        intro he
        exact hne2 (pos_inj hq' hb (Nat.eq_of_beq_eq_true he))
      have hX1 : (onehot X (sides k cv M c) (mkSide k cv a b)).testBit
          (16 * (p' * k + q') + σ') = true := by
        refine testBit_lorL (memS hp0' hp' hq0' hq' hpq') ?_
        rw [hne2']
        change (1 <<< (Nat.add (mkSide k cv p' q').pos16 (dig X (mkSide k cv p' q').pos))).testBit _
          = true
        rw [hσ', Nat.add_eq, hbit, Nat.testBit_shiftLeft]
        simp
      have hP : (pset k M (mkSide k cv p q) j).testBit (16 * (p' * k + q') + σ') = true := by
        refine testBit_lorRange hp' ?_
        have e1 : bit M (Nat.add (Nat.add (mkSide k cv p q).kkp (Nat.mul k (Nat.succ j))) p') =
            true := by
          rw [hcyc] at hc1
          rw [bit_eq, ← hc1]
          congr 1
          simp only [mkSide, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
          ring
        rw [e1]
        change ((sb k M (mkSide k cv p q).q j) <<< (Nat.mul (Nat.mul 16 k) p')).testBit _ = true
        rw [Nat.testBit_shiftLeft]
        have e3 : 16 * (p' * k + q') + σ' - Nat.mul (Nat.mul 16 k) p' = 16 * q' + σ' := by
          simp only [Nat.mul_eq]; rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 16 p',
            Nat.mul_assoc p' 16 k, Nat.mul_comm p' (16 * k)]; omega
        have e4 : 16 * (p' * k + q') + σ' ≥ Nat.mul (Nat.mul 16 k) p' := by
          have := e3; simp only [Nat.mul_eq] at this ⊢; omega
        rw [e3]
        simp only [e4, decide_true, Bool.true_and]
        refine testBit_lorRange hq' ?_
        have e2 : bit M (Nat.add (Nat.add (Nat.mul (Nat.mul k k) (Nat.succ j)) (Nat.mul k q'))
            (mkSide k cv p q).q) = true := by
          rw [hcyc] at hc2
          rw [bit_eq, ← hc2]
          congr 1
          simp only [mkSide, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
          ring
        rw [e2]
        change (65535 <<< (Nat.mul 16 q')).testBit _ = true
        rw [Nat.mul_eq, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, t65535 h16]
        simp
      have hi : p' * k + q' < Nat.mul k k := by
        rw [Nat.mul_eq]
        calc p' * k + q' < p' * k + k := by omega
          _ = (p' + 1) * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have hb16 : 16 * (p' * k + q') + σ' < rowBits k := by
        simp only [rowBits, Nat.mul_eq] at hi ⊢; omega
      -- so the bit is not in `repNot`
      have hR : (repNot k M (sigmaT k T c a b p q) j).testBit (16 * (p' * k + q') + σ') =
          false := by
        have := congrArg (fun z => Nat.testBit z (rowBits k * j + (16 * (p' * k + q') + σ'))) hz
        simp only [testBit_land, Nat.zero_testBit, testBit_cat (rowMask_eq k) _ _ hb16, hj,
          decide_true, Bool.true_and, hX1, hP, Bool.and_true] at this
        have hs : sigmaT k T c a b p q = dig X (mkSide k cv p q).pos := by
          simp only [X, sigmaT, mkSide]
        rw [hs]
        exact this
      have hW : Nat.land (Nat.xor (Nat.shiftRight M (Nat.add (Nat.mul (Nat.mul k k)
          (sigmaT k T c a b p q)) (Nat.mul k (Nat.succ j)))) 65535) 65535 < 2 ^ 16 :=
        Nat.and_lt_two_pow _ (by decide)
      have hR' := hR
      unfold repNot at hR'
      rw [testBit_spread hW _ h16] at hR'
      simp only [hi, decide_true, Bool.true_and, testBit_land, testBit_xor',
        testBit_shiftRight', t65535 h16, Bool.and_true, Bool.xor_true, Bool.not_eq_false'] at hR'
      rw [hcyc]
      convert hR' using 2
      simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
      ring
  refine ⟨fun hd hs => ?_, fun hd hs => ?_, fun hd hs => (key hd hs).1.2.2.1,
    fun hd hs => (key hd hs).1.2.2.2, fun hd hs hs' hr hr' h₁ h₂ => ?_⟩
  · exact (key hd hs).1.1
  · rw [hk]; exact (key hd hs).1.2.1
  · exact (key hd hs).2 _ _ hs' _ hr hr' h₁ h₂ (dig_lt _ _)

/-! ### Assembling the parts -/

/-- `P c` for all `c < k`, assembled from the parts. -/
theorem allLt_zero {P : ℕ → Prop} : ∀ c < 0, P c := fun _ h => absurd h (Nat.not_lt_zero _)

theorem allLt_succ {P : ℕ → Prop} {k : ℕ} (h : P k) (h' : ∀ c < k, P c) : ∀ c < k + 1, P c :=
  fun c hc => (Nat.lt_succ_iff_lt_or_eq.mp hc).elim (h' c) fun e => e ▸ h

/-- All parts at once, for small codes, where one theorem suffices. -/
theorem allParts {k : ℕ} {cv : List ℕ} {M : ℕ} {T : List (List (List ℕ))}
    (h : allRange k (fun c => checkPart k cv M (nth [] T c) c) = true) :
    ∀ c < k, checkPart k cv M (nth [] T c) c = true :=
  allRange_iff.mp h

end FastRef

namespace IntegralAtom

open FastRef

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a lawful code `(k, cv, M)`
with a map `π` onto the atoms of `ofCycles g` that passes `FastRef.checkQuot`, and with a local
strategy, given by the rows `T`, whose parts pass `FastRef.checkPart`. -/
theorem representable_of_fastRefinement {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (k : ℕ) (cv : List ℕ) (M : ℕ) (π : List ℕ) (T : List (List (List ℕ)))
    (hl : checkLawful k cv M = true) (hq : checkQuot k M (cycleCode g) π = true)
    (ht : ∀ c < k, checkPart k cv M (RACert.nth [] T c) c = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  obtain ⟨X, hX, ⟨R⟩⟩ := CycleCode.exists_rep_of_isStrategy (lawful_of_checkLawful hl)
    (isStrategy_of_checkPart ht)
  exact (cycleCodeSound g).representable_iff.mpr ⟨X, hX, ⟨mapRep R hq⟩⟩

/-- The complex algebra of `ofCycles g` is representable when it has a local strategy, given by
the rows `T` as in `representable_of_fastRefinement`. The code `(cv, M)` must be that of
`ofCycles g`, which `FastRef.checkQuot` checks for the identity map. -/
theorem representable_of_fastStrategy {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (cv : List ℕ) (M : ℕ) (T : List (List (List ℕ)))
    (hl : checkLawful (1 + s + 2 * n) cv M = true)
    (hq : checkQuot (1 + s + 2 * n) M (cycleCode g) (List.range (1 + s + 2 * n)) = true)
    (ht : ∀ c < 1 + s + 2 * n, checkPart (1 + s + 2 * n) cv M (RACert.nth [] T c) c = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) :=
  representable_of_fastRefinement _ cv M _ T hl hq ht

end IntegralAtom

end Cslib.RelationAlgebra
