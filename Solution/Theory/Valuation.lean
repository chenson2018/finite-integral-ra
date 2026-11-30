/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Strategy
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Data.ZMod.Basic

/-!
# Representations from valuation colourings

The points of the representations in this file are the sequences of digits modulo `p`, indexed by
the integers, that vanish below some index. Two distinct points first differ at some index `n`,
and the atom that labels the pair is a function `col r d` of the residue `r` of `n` modulo a
period `m` and of the digit `d` of the difference at `n`.

Whether this is a network is a finite condition on `col`, `CycleCode.IsValuation`, which
`CycleCode.checkValuation` decides. The main results are `CycleCode.valuationRep` and
`IntegralAtom.representable_of_valuation`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

/-- The sequences of digits modulo `p`, indexed by the integers, that vanish below some index. -/
def DigitSeq (p : ℕ) : Type := {f : ℤ → ZMod p // ∃ N : ℤ, ∀ n < N, f n = 0}

namespace DigitSeq

variable {p : ℕ} {x y z : DigitSeq p} {n n' : ℤ}

instance : Nonempty (DigitSeq p) := ⟨⟨fun _ => 0, 0, fun _ _ => rfl⟩⟩

/-- `n` is the first index at which `x` and `y` differ. -/
def IsLead (x y : DigitSeq p) (n : ℤ) : Prop := x.val n ≠ y.val n ∧ ∀ i < n, x.val i = y.val i

theorem IsLead.ne (h : IsLead x y n) : x ≠ y := fun hxy => h.1 (hxy ▸ rfl)

theorem IsLead.symm (h : IsLead x y n) : IsLead y x n :=
  ⟨h.1.symm, fun i hi => (h.2 i hi).symm⟩

theorem IsLead.unique (h : IsLead x y n) (h' : IsLead x y n') : n = n' := by
  rcases lt_trichotomy n n' with hlt | rfl | hlt
  · exact absurd (h'.2 n hlt) h.1
  · rfl
  · exact absurd (h.2 n' hlt) h'.1

theorem exists_isLead (h : x ≠ y) : ∃ n, IsLead x y n := by
  obtain ⟨Nx, hx⟩ := x.property
  obtain ⟨Ny, hy⟩ := y.property
  have hne : ∃ n, x.val n ≠ y.val n := by
    by_contra hall
    exact h (Subtype.ext (funext fun n => not_not.mp fun hn => hall ⟨n, hn⟩))
  classical
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd (P := fun n => x.val n ≠ y.val n)
    ⟨min Nx Ny, fun n hn => by
      by_contra hlt
      have hlt := not_le.mp hlt
      exact hn (by
        rw [hx n (hlt.trans_le (min_le_left _ _)), hy n (hlt.trans_le (min_le_right _ _))])⟩
    hne
  exact ⟨n, hn, fun i hi => not_not.mp fun hi' => absurd (hmin i hi') (not_le.mpr hi)⟩

/-- The digit of `y - x` at `n`, as a natural number. -/
def digit (x y : DigitSeq p) (n : ℤ) : ℕ := (y.val n - x.val n).val

/-- The sequence `x` with `d` added to its digit at `n`. -/
def add (x : DigitSeq p) (n : ℤ) (d : ZMod p) : DigitSeq p :=
  ⟨fun i => x.val i + if i = n then d else 0, by
    obtain ⟨N, hN⟩ := x.property
    refine ⟨min N n, fun i hi => ?_⟩
    have h₁ : i < N := hi.trans_le (min_le_left _ _)
    have h₂ : i ≠ n := (hi.trans_le (min_le_right _ _)).ne
    simp [hN i h₁, h₂]⟩

theorem add_val_self (x : DigitSeq p) (n : ℤ) (d : ZMod p) : (x.add n d).val n = x.val n + d := by
  simp [add]

theorem add_val_of_ne (x : DigitSeq p) {i n : ℤ} (d : ZMod p) (h : i ≠ n) :
    (x.add n d).val i = x.val i := by
  simp [add, h]

theorem isLead_add (x : DigitSeq p) (n : ℤ) {d : ZMod p} (hd : d ≠ 0) : IsLead x (x.add n d) n :=
  ⟨by rw [add_val_self]; exact fun h => hd (left_eq_add.mp h),
    fun i hi => (add_val_of_ne x d hi.ne).symm⟩

theorem IsLead.trans_lt (h₁ : IsLead x z n) (h₂ : IsLead z y n') (h : n < n') :
    IsLead x y n ∧ digit x y n = digit x z n := by
  have hz : z.val n = y.val n := h₂.2 n h
  exact ⟨⟨hz ▸ h₁.1, fun i hi => (h₁.2 i hi).trans (h₂.2 i (hi.trans h))⟩, by rw [digit, digit, hz]⟩

theorem IsLead.trans_gt (h₁ : IsLead x z n) (h₂ : IsLead z y n') (h : n' < n) :
    IsLead x y n' ∧ digit x y n' = digit z y n' := by
  have hx : x.val n' = z.val n' := h₁.2 n' h
  exact ⟨⟨hx ▸ h₂.1, fun i hi => (h₁.2 i (hi.trans h)).trans (h₂.2 i hi)⟩,
    by rw [digit, digit, hx]⟩

theorem IsLead.digit_pos (h : IsLead x y n) : 0 < digit x y n :=
  Nat.pos_of_ne_zero fun h0 => h.1 (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm

theorem natCast_ne_zero {d : ℕ} (h₀ : 0 < d) (h : d < p) : (d : ZMod p) ≠ 0 := fun h' => by
  have := congrArg ZMod.val h'
  rw [ZMod.val_natCast_of_lt h, ZMod.val_zero] at this
  omega

/-- The digit added by `add`. -/
theorem digit_add (x : DigitSeq p) (n : ℤ) {d : ℕ} (hd : d < p) :
    digit x (x.add n (d : ZMod p)) n = d := by
  rw [digit, add_val_self, add_sub_cancel_left, ZMod.val_natCast_of_lt hd]

section

variable [NeZero p]

theorem digit_lt (x y : DigitSeq p) (n : ℤ) : digit x y n < p := ZMod.val_lt _

theorem IsLead.digit_symm (h : IsLead x y n) : digit y x n = p - digit x y n := by
  have hne : y.val n - x.val n ≠ 0 := sub_ne_zero.mpr h.1.symm
  rw [digit, digit, ← neg_sub, ZMod.neg_val]
  simp only [hne, ↓reduceIte]

/-- If `x` and `y` agree at the common first index at which they differ from `z`, then the
digits there are opposite. -/
theorem IsLead.digit_of_eq (h₁ : IsLead x z n) (h : x.val n = y.val n) :
    digit z y n = p - digit x z n := by
  rw [← h₁.digit_symm, digit, digit, h]

/-- If `x` and `y` differ at the common first index at which they differ from `z`, then the
digits there add up. -/
theorem IsLead.trans_eq (h₁ : IsLead x z n) (h₂ : IsLead z y n) (h : x.val n ≠ y.val n) :
    IsLead x y n ∧ digit x y n = (digit x z n + digit z y n) % p :=
  ⟨⟨h, fun i hi => (h₁.2 i hi).trans (h₂.2 i hi)⟩, by
    rw [digit, digit, digit, ← ZMod.val_add, sub_add_sub_cancel']⟩

end

/-- The first index at which `x` and `y` differ. -/
noncomputable def lead (x y : DigitSeq p) : ℤ :=
  open Classical in if h : x = y then 0 else (exists_isLead h).choose

theorem isLead_lead (h : x ≠ y) : IsLead x y (lead x y) := by
  simp only [lead, h, ↓reduceDIte]
  exact (exists_isLead h).choose_spec

theorem IsLead.lead_eq (h : IsLead x y n) : lead x y = n := (isLead_lead h.ne).unique h

/-- The residue of an index modulo the period. -/
def res (m : ℕ) (n : ℤ) : ℕ := (n % (m : ℤ)).toNat

theorem res_lt {m : ℕ} (hm : 0 < m) (n : ℤ) : res m n < m := by
  have h₁ := Int.emod_nonneg n (by omega : (m : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < m)
  unfold res
  omega

theorem res_natCast {m r : ℕ} (hr : r < m) : res m (r : ℤ) = r := by
  unfold res
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem exists_lt_res {m r : ℕ} (hr : r < m) (n : ℤ) : ∃ n' < n, res m n' = r := by
  refine ⟨r + (n / m - 1) * m, ?_, ?_⟩
  · have h₁ := Int.emod_add_mul_ediv n m
    have h₂ := Int.emod_nonneg n (by omega : (m : ℤ) ≠ 0)
    have h₃ : (n / (m : ℤ) - 1) * m = m * (n / m) - m := by rw [sub_mul, one_mul, mul_comm]
    omega
  · unfold res
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    simp

theorem exists_gt_res {m r : ℕ} (hr : r < m) (n : ℤ) : ∃ n', n < n' ∧ res m n' = r := by
  refine ⟨r + (n / m + 1) * m, ?_, ?_⟩
  · have h₁ := Int.emod_add_mul_ediv n m
    have h₂ := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < m)
    have h₃ : (n / (m : ℤ) + 1) * m = m * (n / m) + m := by rw [add_mul, one_mul, mul_comm]
    omega
  · unfold res
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    simp

/-- The label of a pair of sequences: `0` for a pair of equal sequences, and otherwise the value
of `col` at the residue of the first index at which they differ and the digit of the difference
there. -/
noncomputable def label (m : ℕ) (col : ℕ → ℕ → ℕ) (x y : DigitSeq p) : ℕ :=
  open Classical in if x = y then 0 else col (res m (lead x y)) (digit x y (lead x y))

theorem label_self (m : ℕ) (col : ℕ → ℕ → ℕ) (x : DigitSeq p) : label m col x x = 0 := by
  simp [label]

theorem IsLead.label_eq (h : IsLead x y n) (m : ℕ) (col : ℕ → ℕ → ℕ) :
    label m col x y = col (res m n) (digit x y n) := by
  simp only [label, h.ne, ↓reduceIte, h.lead_eq]

end DigitSeq

namespace CycleCode

open DigitSeq

variable (C : CycleCode)

/-- The conditions on `col` under which `DigitSeq.label m col` is a network on `DigitSeq p`. The
arguments of `col` are a residue `r < m` and a digit `0 < d < p`. -/
structure IsValuation (m p : ℕ) (col : ℕ → ℕ → ℕ) : Prop where
  pos_m : 0 < m
  pos {r d : ℕ} : r < m → 0 < d → d < p → 0 < col r d
  lt {r d : ℕ} : r < m → 0 < d → d < p → col r d < C.k
  conv {r d : ℕ} : r < m → 0 < d → d < p → col r (p - d) = C.conv (col r d)
  /-- Differences that first differ at different indices. -/
  lower {r d r' d' : ℕ} : r < m → 0 < d → d < p → r' < m → 0 < d' → d' < p →
    C.cyc (col r d) (col r' d') (col r d) = true ∧ C.cyc (col r d) (col r' d') (col r' d') = true
  /-- Differences that cancel at the first index. -/
  cancel {r d r' d' : ℕ} : r < m → 0 < d → d < p → r' < m → 0 < d' → d' < p →
    C.cyc (col r d) (col r (p - d)) (col r' d') = true
  /-- Differences that first differ at the same index and do not cancel there. -/
  same {r d d' : ℕ} : r < m → 0 < d → d < p → 0 < d' → d' < p → 0 < (d + d') % p →
    C.cyc (col r d) (col r d') (col r ((d + d') % p)) = true
  surj {a : ℕ} : 0 < a → a < C.k → ∃ r < m, ∃ d < p, 0 < d ∧ col r d = a
  wit {r d a b : ℕ} : r < m → 0 < d → d < p → 0 < a → a < C.k → 0 < b → b < C.k →
    C.cyc a b (col r d) = true →
    a = col r d ∨ b = col r d ∨
    (∃ r' < m, ∃ d' < p, 0 < d' ∧ a = col r' d' ∧ b = col r' (p - d')) ∨
    ∃ d₁ < p, ∃ d₂ < p, 0 < d₁ ∧ 0 < d₂ ∧ (d₁ + d₂) % p = d ∧ a = col r d₁ ∧ b = col r d₂

variable {C}

section

variable {m p : ℕ} [NeZero p] {col : ℕ → ℕ → ℕ} (hC : C.Lawful) (hV : C.IsValuation m p col)
  {x y : DigitSeq p}

include hC hV in
theorem label_lt (x y : DigitSeq p) : label m col x y < C.k := by
  by_cases h : x = y
  · rw [h, label_self]
    exact hC.pos
  · obtain ⟨n, hn⟩ := exists_isLead h
    rw [hn.label_eq]
    exact hV.lt (res_lt hV.pos_m n) hn.digit_pos (digit_lt x y n)

include hV in
theorem label_conv {n : ℤ} (h : IsLead x y n) :
    label m col y x = C.conv (label m col x y) := by
  rw [h.label_eq, h.symm.label_eq, h.digit_symm]
  exact hV.conv (res_lt hV.pos_m n) h.digit_pos (digit_lt x y n)

/-- The network on `DigitSeq p` given by a valuation colouring. -/
noncomputable def valuationRep : C.Rep (DigitSeq p) where
  L := label m col
  lt := label_lt hC hV
  eq_zero_iff x y := by
    constructor
    · intro h
      by_contra hxy
      obtain ⟨n, hn⟩ := exists_isLead hxy
      rw [hn.label_eq] at h
      exact absurd h (hV.pos (res_lt hV.pos_m n) hn.digit_pos (digit_lt x y n)).ne'
    · rintro rfl
      exact label_self m col x
  cyc x y z := by
    have hlt := label_lt hC hV
    by_cases hxz : x = z
    · subst hxz
      rw [label_self]
      exact (hC.cyc_zero_left (hlt x y) (hlt x y)).mpr rfl
    by_cases hzy : z = y
    · subst hzy
      rw [label_self]
      exact (hC.cyc_zero_right (hlt x z) (hlt x z)).mpr rfl
    obtain ⟨n₁, h₁⟩ := exists_isLead hxz
    obtain ⟨n₂, h₂⟩ := exists_isLead hzy
    by_cases hxy : x = y
    · subst hxy
      rw [label_self]
      exact (hC.cyc_zero (hlt x z) (hlt z x)).mpr (label_conv hV h₁)
    obtain ⟨n₃, h₃⟩ := exists_isLead hxy
    have hr := res_lt hV.pos_m
    rw [h₁.label_eq, h₂.label_eq, h₃.label_eq]
    rcases lt_trichotomy n₁ n₂ with h | rfl | h
    · obtain ⟨h₄, h₅⟩ := h₁.trans_lt h₂ h
      obtain rfl := h₃.unique h₄
      rw [h₅]
      exact (hV.lower (hr _) h₁.digit_pos (digit_lt _ _ _) (hr _) h₂.digit_pos (digit_lt _ _ _)).1
    · by_cases hd : x.val n₁ = y.val n₁
      · rw [h₁.digit_of_eq hd]
        exact hV.cancel (hr _) h₁.digit_pos (digit_lt _ _ _) (hr _) h₃.digit_pos (digit_lt _ _ _)
      · obtain ⟨h₄, h₅⟩ := h₁.trans_eq h₂ hd
        obtain rfl := h₃.unique h₄
        rw [h₅]
        exact hV.same (hr _) h₁.digit_pos (digit_lt _ _ _) h₂.digit_pos (digit_lt _ _ _)
          (h₅ ▸ h₃.digit_pos)
    · obtain ⟨h₄, h₅⟩ := h₁.trans_gt h₂ h
      obtain rfl := h₃.unique h₄
      rw [h₅]
      exact (hV.lower (hr _) h₁.digit_pos (digit_lt _ _ _) (hr _) h₂.digit_pos (digit_lt _ _ _)).2
  wit x y a b ha hb hab := by
    have hlt := label_lt hC hV
    have hr := res_lt hV.pos_m
    rcases Nat.eq_zero_or_pos a with rfl | ha₀
    · exact ⟨x, label_self m col x, (hC.cyc_zero_left hb (hlt x y)).mp hab⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb₀
    · exact ⟨y, (hC.cyc_zero_right ha (hlt x y)).mp hab, label_self m col y⟩
    by_cases hxy : x = y
    · subst hxy
      rw [label_self] at hab
      obtain rfl := (hC.cyc_zero ha hb).mp hab
      obtain ⟨r, hr', d, hd, hd₀, rfl⟩ := hV.surj ha₀ ha
      have hz := isLead_add x (r : ℤ) (natCast_ne_zero hd₀ hd)
      have hxz : label m col x (x.add (r : ℤ) (d : ZMod p)) = col r d := by
        rw [hz.label_eq, res_natCast hr', digit_add x _ hd]
      exact ⟨_, hxz, by rw [label_conv hV hz, hxz]⟩
    obtain ⟨n, hn⟩ := exists_isLead hxy
    rw [hn.label_eq] at hab
    rcases hV.wit (hr n) hn.digit_pos (digit_lt x y n) ha₀ ha hb₀ hb hab with
      rfl | rfl | ⟨r', hr', d', hd', hd'₀, rfl, rfl⟩ |
      ⟨d₁, hd₁, d₂, hd₂, hd₁₀, hd₂₀, hsum, rfl, rfl⟩
    · -- the witness differs from `y` above `n`
      obtain ⟨r', hr', d', hd', hd'₀, rfl⟩ := hV.surj hb₀ hb
      obtain ⟨n', hn', rfl⟩ := exists_gt_res hr' n
      have hd : -(d' : ZMod p) ≠ 0 := neg_ne_zero.mpr (natCast_ne_zero hd'₀ hd')
      have hz := (isLead_add y n' hd).symm
      have hxz : IsLead x (y.add n' (-(d' : ZMod p))) n :=
        ⟨by rw [add_val_of_ne y _ hn'.ne]; exact hn.1,
          fun i hi => by rw [add_val_of_ne y _ (hi.trans hn').ne]; exact hn.2 i hi⟩
      refine ⟨y.add n' (-(d' : ZMod p)), ?_, ?_⟩
      · rw [hxz.label_eq, DigitSeq.digit, add_val_of_ne y _ hn'.ne]
        rfl
      · rw [hz.label_eq, DigitSeq.digit, add_val_self, sub_add_cancel_left, neg_neg,
          ZMod.val_natCast_of_lt hd']
    · -- the witness differs from `x` above `n`
      obtain ⟨r', hr', d', hd', hd'₀, rfl⟩ := hV.surj ha₀ ha
      obtain ⟨n', hn', rfl⟩ := exists_gt_res hr' n
      have hz := isLead_add x n' (natCast_ne_zero hd'₀ hd')
      have hzy : IsLead (x.add n' (d' : ZMod p)) y n :=
        ⟨by rw [add_val_of_ne x _ hn'.ne]; exact hn.1,
          fun i hi => by rw [add_val_of_ne x _ (hi.trans hn').ne]; exact hn.2 i hi⟩
      refine ⟨x.add n' (d' : ZMod p), ?_, ?_⟩
      · rw [hz.label_eq, digit_add x _ hd']
      · rw [hzy.label_eq, DigitSeq.digit, add_val_of_ne x _ hn'.ne]
        rfl
    · -- the witness differs from `x` below `n`
      obtain ⟨n', hn', rfl⟩ := exists_lt_res hr' n
      have hd := natCast_ne_zero hd'₀ hd'
      have hz := isLead_add x n' hd
      have hxy' : x.val n' = y.val n' := hn.2 n' hn'
      have hzy : IsLead (x.add n' (d' : ZMod p)) y n' :=
        ⟨by rw [add_val_self, hxy']; exact fun h => hd (add_eq_left.mp h),
          fun i hi => by rw [add_val_of_ne x _ hi.ne]; exact hn.2 i (hi.trans hn')⟩
      refine ⟨x.add n' (d' : ZMod p), ?_, ?_⟩
      · rw [hz.label_eq, digit_add x _ hd']
      · rw [hzy.label_eq, hz.digit_of_eq hxy', digit_add x _ hd']
    · -- the witness differs from `x` at `n`
      have hz := isLead_add x n (natCast_ne_zero hd₁₀ hd₁)
      have hsub : y.val n - x.val n = ((d₁ + d₂ : ℕ) : ZMod p) := by
        apply ZMod.val_injective p
        rw [ZMod.val_natCast, hsum]
        rfl
      have hval : y.val n - (x.add n (d₁ : ZMod p)).val n = (d₂ : ZMod p) := by
        rw [add_val_self, ← sub_sub, hsub, Nat.cast_add, add_sub_cancel_left]
      have hzy : IsLead (x.add n (d₁ : ZMod p)) y n :=
        ⟨fun h => natCast_ne_zero hd₂₀ hd₂ (by rw [← hval, h, sub_self]),
          fun i hi => by rw [add_val_of_ne x _ hi.ne]; exact hn.2 i hi⟩
      refine ⟨x.add n (d₁ : ZMod p), ?_, ?_⟩
      · rw [hz.label_eq, digit_add x _ hd₁]
      · rw [hzy.label_eq, DigitSeq.digit, hval, ZMod.val_natCast_of_lt hd₂]

end

variable (C)

/-- Check that `col` is a valuation colouring. -/
def checkValuation (m p : ℕ) (col : ℕ → ℕ → ℕ) : Bool :=
  decide (0 < m) &&
  ((List.range m).all fun r => (List.range p).all fun d => imp (decide (0 < d)) <|
    decide (0 < col r d) && decide (col r d < C.k) &&
    decide (col r (p - d) = C.conv (col r d)) &&
    ((List.range m).all fun r' => (List.range p).all fun d' => imp (decide (0 < d')) <|
      C.cyc (col r d) (col r' d') (col r d) && C.cyc (col r d) (col r' d') (col r' d') &&
      C.cyc (col r d) (col r (p - d)) (col r' d')) &&
    ((List.range p).all fun d' => imp (decide (0 < d') && decide (0 < (d + d') % p)) <|
      C.cyc (col r d) (col r d') (col r ((d + d') % p))) &&
    ((List.range C.k).all fun a => (List.range C.k).all fun b =>
      imp (decide (0 < a) && decide (0 < b) && C.cyc a b (col r d)) <|
        decide (a = col r d) || decide (b = col r d) ||
        ((List.range m).any fun r' => (List.range p).any fun d' =>
          decide (0 < d') && decide (a = col r' d') && decide (b = col r' (p - d'))) ||
        ((List.range p).any fun d₁ => (List.range p).any fun d₂ =>
          decide (0 < d₁) && decide (0 < d₂) && decide ((d₁ + d₂) % p = d) &&
          decide (a = col r d₁) && decide (b = col r d₂)))) &&
  ((List.range C.k).all fun a => imp (decide (0 < a)) <|
    (List.range m).any fun r => (List.range p).any fun d => decide (0 < d) && decide (col r d = a))

variable {C}

theorem isValuation_of_checkValuation {m p : ℕ} {col : ℕ → ℕ → ℕ}
    (h : C.checkValuation m p col = true) : C.IsValuation m p col := by
  simp only [checkValuation, List.all_eq_true, List.any_eq_true, List.mem_range, imp_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_imp] at h
  obtain ⟨⟨hm, h⟩, hs⟩ := h
  have key {r d : ℕ} (hr : r < m) (hd₀ : 0 < d) (hd : d < p) := h r hr d hd hd₀
  exact
    { pos_m := hm
      pos := fun hr hd₀ hd => (key hr hd₀ hd).1.1.1.1.1
      lt := fun hr hd₀ hd => (key hr hd₀ hd).1.1.1.1.2
      conv := fun hr hd₀ hd => (key hr hd₀ hd).1.1.1.2
      lower := fun hr hd₀ hd hr' hd'₀ hd' =>
        ⟨((key hr hd₀ hd).1.1.2 _ hr' _ hd' hd'₀).1.1, ((key hr hd₀ hd).1.1.2 _ hr' _ hd' hd'₀).1.2⟩
      cancel := fun hr hd₀ hd hr' hd'₀ hd' => ((key hr hd₀ hd).1.1.2 _ hr' _ hd' hd'₀).2
      same := fun hr hd₀ hd hd'₀ hd' hs => (key hr hd₀ hd).1.2 _ hd' hd'₀ hs
      surj := fun ha₀ ha => by
        obtain ⟨r, hr, d, hd, hd₀, h⟩ := hs _ ha ha₀
        exact ⟨r, hr, d, hd, hd₀, h⟩
      wit := fun hr hd₀ hd ha₀ ha hb₀ hb hab => by
        rcases (key hr hd₀ hd).2 _ ha _ hb ha₀ hb₀ hab with ((h | h) | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · obtain ⟨r', hr', d', hd', ⟨hd'₀, h₁⟩, h₂⟩ := h
          exact .inr (.inr (.inl ⟨r', hr', d', hd', hd'₀, h₁, h₂⟩))
        · obtain ⟨d₁, hd₁, d₂, hd₂, ⟨⟨⟨hd₁₀, hd₂₀⟩, hsum⟩, h₁⟩, h₂⟩ := h
          exact .inr (.inr (.inr ⟨d₁, hd₁, d₂, hd₂, hd₁₀, hd₂₀, hsum, h₁, h₂⟩)) }

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a valuation colouring with
period `m` and digits modulo `p`, given as the list of the rows `r < m` of the codes of
`col r d` for `d < p`, that passes `CycleCode.checkValuation`. -/
theorem representable_of_valuation {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (m p : ℕ) [NeZero p]
    (t : List (List ℕ))
    (h : (cycleCode g).checkValuation m p (fun r d => (t.getD r []).getD d 0) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) :=
  (cycleCodeSound g).representable_iff.mpr
    ⟨DigitSeq p, inferInstance, ⟨CycleCode.valuationRep (cycleCodeSound g).lawful
      (CycleCode.isValuation_of_checkValuation h)⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
