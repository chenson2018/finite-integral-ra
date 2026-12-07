/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Valuation
public import Mathlib.Data.Nat.Pairing

/-!
# Splitting off a triangle-free atom

Let `t` and `s` be two symmetric diversity atoms of a coded atom structure `C`, and let `B` be the
structure in which `t` is merged into `s` (`CycleCode.erase`: the atoms other than `t`, with the
cycles of `C` among them). `C` is a triangle-free split of `B` when its diversity cycles are the
triples that become cycles of `B` when `t` is replaced by `s`, except `(t, t, t)`
(`CycleCode.IsTriangleFreeSplit`). For example, $443_{1316}$ is such a split of $17_{37}$, whose
symmetric atom is split into `a` and the triangle-free `b`.

Then a representation of `B` in which every cycle has witnesses outside any given finite set of
points gives a representation of `C` on the natural numbers. The points `0, 1, 2, ...` are chosen
one after the other among the points of the representation of `B`, each new point a fresh witness
for a cycle of `C` on a pair of earlier points, in an order that comes back to every pair and
every cycle. The edges from the new point to the two ends of the pair get the two atoms of the
cycle, which are atoms of `B` when `t` is replaced by `s`, and every other edge from the new point
gets its atom in `B`, where `s` stays `s`. An edge labelled `t` thus always comes with a point of
the cycle it witnesses, and a triangle of three such edges would have been the cycle `(t, t, t)`
on an edge labelled `t`, which is not a cycle of `C`. So every triangle is a cycle of `C`.

The representations of `B` by valuations (`Solution.Theory.Valuation`) have such fresh witnesses:
a witness can be changed at a digit far beyond the first index at which it differs from the given
points (`CycleCode.valuationRep_hasFreshWitnesses`). The main results are
`TriangleFreeSplit.rep` and `IntegralAtom.representable_of_triangleFreeSplit`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace TriangleFreeSplit

variable (t s : ℕ)

/-- The atom of `C` for the atom `c` of the structure without `t`. -/
def lift (c : ℕ) : ℕ := if c < t then c else c + 1

/-- The atom of the structure without `t` for an atom `c ≠ t` of `C`. -/
def lower (c : ℕ) : ℕ := if c < t then c else c - 1

/-- The atom `t` merged into `s`. -/
def unsplit (c : ℕ) : ℕ := if c = t then s else c

/-- The atom of the merged structure for an atom of `C`. -/
def proj (c : ℕ) : ℕ := lower t (unsplit t s c)

/-- The atom of an edge with the atom `c` of the merged structure that is marked to be labelled
`t` or not. -/
def color (c : ℕ) (m : Bool) : ℕ := if m then t else lift t c

variable {t s}

theorem lower_lift (c : ℕ) : lower t (lift t c) = c := by
  unfold lower lift
  split_ifs <;> omega

theorem lift_lower {c : ℕ} (h : c ≠ t) : lift t (lower t c) = c := by
  unfold lower lift
  split_ifs <;> omega

theorem lift_ne (c : ℕ) : lift t c ≠ t := by
  unfold lift
  split_ifs <;> omega

theorem lift_injective : Function.Injective (lift t) := fun a b h => by
  rw [← lower_lift (t := t) a, h, lower_lift]

theorem lift_lt {k c : ℕ} (ht : t < k) (h : c < k - 1) : lift t c < k := by
  unfold lift
  split_ifs <;> omega

theorem lower_lt {k c : ℕ} (ht : t < k) (h : c < k) (hc : c ≠ t) : lower t c < k - 1 := by
  unfold lower
  split_ifs <;> omega

theorem lift_eq_zero_iff (ht : 0 < t) {c : ℕ} : lift t c = 0 ↔ c = 0 := by
  unfold lift
  split_ifs with hc
  · exact Iff.rfl
  · constructor
    · intro e
      exact absurd e (by simp)
    · intro e
      omega

theorem lower_pos (ht : 0 < t) {c : ℕ} (h : 0 < c) (hc : c ≠ t) : 0 < lower t c := by
  unfold lower
  split_ifs <;> omega

theorem unsplit_ne (hs : s ≠ t) (c : ℕ) : unsplit t s c ≠ t := by
  unfold unsplit
  split_ifs with h
  · exact hs
  · exact h

theorem lift_proj (hs : s ≠ t) (c : ℕ) : lift t (proj t s c) = unsplit t s c :=
  lift_lower (unsplit_ne hs c)

theorem proj_color {c : ℕ} {m : Bool} (h : m = true → c = lower t s) :
    proj t s (color t c m) = c := by
  cases m
  · simp only [color, Bool.false_eq_true, ↓reduceIte, proj, unsplit, lift_ne, lower_lift]
  · simp [color, proj, unsplit, h rfl]

theorem unsplit_color (hs : s ≠ t) {c : ℕ} {m : Bool} (h : m = true → c = lower t s) :
    unsplit t s (color t c m) = lift t c := by
  rw [← lift_proj hs, proj_color h]

theorem color_proj (hs : s ≠ t) {a : ℕ} {m : Bool} (h : m = true ↔ a = t) :
    color t (proj t s a) m = a := by
  cases m
  · have ha : a ≠ t := fun e => Bool.false_ne_true (h.mpr e)
    simp only [color, Bool.false_eq_true, ↓reduceIte, lift_proj hs, unsplit, ha]
  · simp [color, h.mp rfl]

end TriangleFreeSplit

namespace CycleCode

open TriangleFreeSplit

/-- The cycle to witness at step `m`: every tuple `(i, j, a, b)` occurs at infinitely many
steps. -/
def defectAt (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (m.unpair.1.unpair.1.unpair.1, m.unpair.1.unpair.1.unpair.2, m.unpair.1.unpair.2.unpair.1,
    m.unpair.1.unpair.2.unpair.2)

variable (C : CycleCode) (t s : ℕ)

/-- The coded atom structure of the atoms of `C` other than `t`, with the cycles of `C` among
them: the atom `c` is the atom `lift t c` of `C`. -/
def erase : CycleCode where
  k := C.k - 1
  conv c := lower t (C.conv (lift t c))
  mask := bits (fun i => C.cyc (lift t (i / (C.k - 1) / (C.k - 1)))
    (lift t (i / (C.k - 1) % (C.k - 1))) (lift t (i % (C.k - 1))))
    ((C.k - 1) * (C.k - 1) * (C.k - 1))

/-- `C` splits the atom `s` of `C.erase t` into `s` and the triangle-free `t`: both atoms are
symmetric, and a triple of diversity atoms is a cycle of `C` when it is a cycle with `t` replaced
by `s`, and is not `(t, t, t)`. -/
def IsTriangleFreeSplit : Prop :=
  0 < t ∧ t < C.k ∧ 0 < s ∧ s < C.k ∧ s ≠ t ∧ C.conv t = t ∧ C.conv s = s ∧
  ∀ a < C.k, ∀ b < C.k, ∀ c < C.k, 0 < a → 0 < b → 0 < c →
    (C.cyc a b c = true ↔
      C.cyc (unsplit t s a) (unsplit t s b) (unsplit t s c) = true ∧ ¬(a = t ∧ b = t ∧ c = t))

instance : Decidable (C.IsTriangleFreeSplit t s) := by
  unfold IsTriangleFreeSplit
  repeat refine @instDecidableAnd _ _ _ ?_
  exact @Nat.decidableBallLT _ _ fun a _ => @Nat.decidableBallLT _ _ fun b _ =>
    @Nat.decidableBallLT _ _ fun c _ => inferInstance

variable {C t s}

theorem erase_cyc {a b c : ℕ} (ha : a < C.k - 1) (hb : b < C.k - 1) (hc : c < C.k - 1) :
    (C.erase t).cyc a b c = C.cyc (lift t a) (lift t b) (lift t c) := by
  have hK : 0 < C.k - 1 := by omega
  have hlt := IntegralAtom.index_lt (IntegralAtom.index_lt ha hb) hc
  change (bits _ _).testBit ((a * (C.k - 1) + b) * (C.k - 1) + c) = _
  rw [testBit_bits, decide_eq_true hlt, Bool.true_and, Nat.add_comm _ c,
    Nat.add_mul_div_right _ _ hK, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hc,
    Nat.mod_eq_of_lt hc, Nat.zero_add, Nat.add_comm _ b, Nat.add_mul_div_right _ _ hK,
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, Nat.zero_add]

namespace IsTriangleFreeSplit

variable (hC : C.Lawful) (h : C.IsTriangleFreeSplit t s)
include hC h

theorem conv_ne {c : ℕ} (hc : c < C.k) (hct : c ≠ t) : C.conv c ≠ t := fun e => hct (by
  rw [← hC.conv_conv hc, e, h.2.2.2.2.2.1])

theorem lift_conv {c : ℕ} (hc : c < C.k - 1) : lift t ((C.erase t).conv c) = C.conv (lift t c) :=
  lift_lower (conv_ne hC h (lift_lt h.2.1 hc) (lift_ne c))

theorem unsplit_conv {c : ℕ} (hc : c < C.k) : unsplit t s (C.conv c) = C.conv (unsplit t s c) := by
  by_cases e : c = t
  · subst e
    simp [unsplit, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1]
  · simp [unsplit, e, conv_ne hC h hc e]

omit hC in
theorem lower_s_lt : lower t s < C.k - 1 := lower_lt h.2.1 h.2.2.2.1 h.2.2.2.2.1

omit hC in
theorem lift_lower_s : lift t (lower t s) = s := lift_lower h.2.2.2.2.1

/-- `C.erase t` is lawful. -/
theorem lawful : (C.erase t).Lawful := by
  obtain ⟨ht, htk, hs, hsk, hst, -⟩ := id h
  have hk : t < C.k := htk
  have l0 : lift t 0 = 0 := (lift_eq_zero_iff ht).mpr rfl
  have hl {c : ℕ} (hc : c < C.k - 1) := lift_lt hk hc
  have hconv {c : ℕ} (hc : c < C.k - 1) := lift_conv hC h hc
  have hpos : 0 < C.k - 1 := by omega
  have hconv_lt {c : ℕ} (hc : c < C.k - 1) : (C.erase t).conv c < C.k - 1 :=
    lower_lt hk (hC.conv_lt (hl hc)) (conv_ne hC h (hl hc) (lift_ne c))
  refine ⟨hpos, hconv_lt, fun hc => lift_injective (t := t) ?_, fun ha hc => ?_, fun hb hc => ?_,
    fun ha hb => ?_, fun ha hb hc hcyc => ?_, fun ha hb hc hcyc => ?_⟩
  · rw [hconv (hconv_lt hc), hconv hc, hC.conv_conv (hl hc)]
  · rw [erase_cyc ha hpos hc, l0, hC.cyc_zero_right (hl ha) (hl hc)]
    exact lift_injective.eq_iff
  · rw [erase_cyc hpos hb hc, l0, hC.cyc_zero_left (hl hb) (hl hc)]
    exact lift_injective.eq_iff
  · rw [erase_cyc ha hb hpos, l0, hC.cyc_zero (hl ha) (hl hb), ← hconv ha]
    exact lift_injective.eq_iff
  · rw [erase_cyc ha hb hc] at hcyc
    rw [erase_cyc (hconv_lt ha) hc hb, hconv ha]
    exact hC.cyc_left (hl ha) (hl hb) (hl hc) hcyc
  · rw [erase_cyc ha hb hc] at hcyc
    rw [erase_cyc (hconv_lt hb) (hconv_lt ha) (hconv_lt hc), hconv ha, hconv hb, hconv hc]
    exact hC.cyc_conv (hl ha) (hl hb) (hl hc) hcyc

theorem erase_conv_lower_s : (C.erase t).conv (lower t s) = lower t s := by
  apply lift_injective (t := t)
  rw [lift_conv hC h (lower_s_lt h), lift_lower_s h, h.2.2.2.2.2.2.1]

/-- A cycle of `C` is a cycle with `t` replaced by `s`. -/
theorem cyc_unsplit {a b c : ℕ} (ha : a < C.k) (hb : b < C.k) (hc : c < C.k)
    (hcyc : C.cyc a b c = true) : C.cyc (unsplit t s a) (unsplit t s b) (unsplit t s c) = true := by
  have hus {c : ℕ} (hc : c < C.k) : unsplit t s c < C.k := by
    unfold unsplit
    split_ifs
    · exact h.2.2.2.1
    · exact hc
  have hu0 : unsplit t s 0 = 0 := by simp [unsplit, h.1.ne]
  rcases Nat.eq_zero_or_pos a with rfl | ha₀
  · rw [(hC.cyc_zero_left hb hc).mp hcyc, hu0]
    exact (hC.cyc_zero_left (hus hb) (hus hb)).mpr rfl
  rcases Nat.eq_zero_or_pos b with rfl | hb₀
  · rw [(hC.cyc_zero_right ha hc).mp hcyc, hu0]
    exact (hC.cyc_zero_right (hus ha) (hus ha)).mpr rfl
  rcases Nat.eq_zero_or_pos c with rfl | hc₀
  · rw [(hC.cyc_zero ha hb).mp hcyc, unsplit_conv hC h ha, hu0]
    exact hC.cyc_conv_self (hus ha)
  exact ((h.2.2.2.2.2.2.2 a ha b hb c hc ha₀ hb₀ hc₀).mp hcyc).1

/-- A cycle of `C` gives a cycle of `C.erase t`. -/
theorem erase_cyc_proj {a b c : ℕ} (ha : a < C.k) (hb : b < C.k) (hc : c < C.k)
    (hcyc : C.cyc a b c = true) :
    (C.erase t).cyc (proj t s a) (proj t s b) (proj t s c) = true := by
  have hst := h.2.2.2.2.1
  have hp {c : ℕ} (hc : c < C.k) : proj t s c < C.k - 1 := by
    refine lower_lt h.2.1 ?_ (unsplit_ne hst c)
    unfold unsplit
    split_ifs
    · exact h.2.2.2.1
    · exact hc
  rw [erase_cyc (hp ha) (hp hb) (hp hc), lift_proj hst, lift_proj hst, lift_proj hst]
  exact cyc_unsplit hC h ha hb hc hcyc

end IsTriangleFreeSplit

namespace Rep

variable {X : Type*}

/-- Every cycle on a pair of points of `R` has witnesses outside any given finite set of
points. -/
def HasFreshWitnesses (R : C.Rep X) : Prop :=
  ∀ (f : ℕ → X) (n : ℕ) (x y : X) (a b : ℕ), 0 < a → a < C.k → 0 < b → b < C.k →
    C.cyc a b (R.L x y) = true → ∃ z, (∀ i < n, f i ≠ z) ∧ R.L x z = a ∧ R.L z y = b

end Rep

open DigitSeq

private theorem exists_bound (g : ℕ → ℤ) (n : ℕ) : ∃ N : ℤ, ∀ i < n, g i < N := by
  induction n with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (g n + 1), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (hN i hi).trans_le (le_max_left _ _)
    · exact (lt_add_one _).trans_le (le_max_right _ _)

/-- The representations by valuations have fresh witnesses: a witness is changed at a digit
beyond the first index at which it differs from the given points. -/
theorem valuationRep_hasFreshWitnesses {m p : ℕ} [NeZero p] {col : ℕ → ℕ → ℕ} (hC : C.Lawful)
    (hV : C.IsValuation m p col) : (valuationRep hC hV).HasFreshWitnesses := by
  intro f n x y a b ha ha' hb hb' hcyc
  obtain ⟨w, wa, wb⟩ := (valuationRep hC hV).wit x y a b ha' hb' hcyc
  have hxw : x ≠ w := fun e => by
    rw [e, (valuationRep hC hV).L_self] at wa
    omega
  have hwy : w ≠ y := fun e => by
    rw [e, (valuationRep hC hV).L_self] at wb
    omega
  obtain ⟨-, -, d, hd, hd₀, -⟩ := hV.surj ha ha'
  have h1 : ((1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero Nat.one_pos (by omega)
  obtain ⟨N, hN⟩ := exists_bound (fun i => lead (f i) w) n
  let e := max N (max (lead x w) (lead w y)) + 1
  have hnew := isLead_add w e h1
  refine ⟨w.add e ((1 : ℕ) : ZMod p), fun i hi => ?_, ?_, ?_⟩
  · by_cases hiw : f i = w
    · rw [hiw]
      exact hnew.ne
    · refine ((isLead_lead hiw).trans_lt hnew ?_).1.ne
      have := hN i hi
      omega
  · have hold := isLead_lead hxw
    obtain ⟨hl, hd⟩ := hold.trans_lt hnew (by omega)
    change label m col x _ = a
    change label m col x w = a at wa
    rw [hl.label_eq, hd, ← hold.label_eq m col]
    exact wa
  · have hold := isLead_lead hwy
    obtain ⟨hl, hd⟩ := hnew.symm.trans_gt hold (by omega)
    change label m col _ y = b
    change label m col w y = b at wb
    rw [hl.label_eq, hd, ← hold.label_eq m col]
    exact wb

end CycleCode

namespace TriangleFreeSplit

/-- A point of the split representation: a point of the representation of the merged structure,
and the earlier points, by their numbers, to which its edges are labelled `t`. -/
structure Point (X : Type*) where
  /-- The point of the representation of the merged structure. -/
  x : X
  /-- The earlier points to which the edge is labelled `t`. -/
  mark : ℕ → Bool

variable {X : Type*}

/-- Whether the edge between the points `i` and `j` of a sequence is labelled `t`, which the later
of the two points records. -/
def edgeMark (f : ℕ → Point X) (i j : ℕ) : Bool :=
  if i = j then false else (f (max i j)).mark (min i j)

theorem edgeMark_comm (f : ℕ → Point X) (i j : ℕ) : edgeMark f i j = edgeMark f j i := by
  simp [edgeMark, eq_comm, max_comm, min_comm]

theorem edgeMark_self (f : ℕ → Point X) (i : ℕ) : edgeMark f i i = false := by
  simp [edgeMark]

theorem edgeMark_of_lt (f : ℕ → Point X) {i j : ℕ} (h : i < j) : edgeMark f i j = (f j).mark i := by
  simp [edgeMark, h.ne, max_eq_right h.le, min_eq_left h.le]

theorem edgeMark_congr {f g : ℕ → Point X} {n i j : ℕ} (hfg : ∀ l < n, f l = g l) (hi : i < n)
    (hj : j < n) : edgeMark f i j = edgeMark g i j := by
  simp [edgeMark, hfg _ (max_lt hi hj)]

variable {C : CycleCode} {t : ℕ} (R : (C.erase t).Rep X) (s : ℕ)

/-- The atom of the edge from the point `i` to the point `j` of a sequence. -/
def label (f : ℕ → Point X) (i j : ℕ) : ℕ := color t (R.L (f i).x (f j).x) (edgeMark f i j)

theorem label_congr {f g : ℕ → Point X} {n i j : ℕ} (hfg : ∀ l < n, f l = g l) (hi : i < n)
    (hj : j < n) : label R f i j = label R g i j := by
  simp [label, hfg i hi, hfg j hj, edgeMark_congr hfg hi hj]

/-- The cycle `(a, b)` on the edge from `i` to `j` must be witnessed at step `n`: both points come
before `n` and the cycle is a cycle of `C` on a pair whose edge is labelled `t` only if its atom
in the merged structure is `s`. -/
def Active (n : ℕ) (f : ℕ → Point X) (i j a b : ℕ) : Prop :=
  i < n ∧ j < n ∧ 0 < a ∧ a < C.k ∧ 0 < b ∧ b < C.k ∧ C.cyc a b (label R f i j) = true ∧
    (edgeMark f i j = true → R.L (f i).x (f j).x = lower t s)

/-- The point `w` is a valid point number `n` after the points `f 0, ..., f (n - 1)`: it is new,
its edges labelled `t` have the atom `s` in the merged structure and form no triangle with an
edge labelled `t`, and it witnesses the cycle that `CycleCode.defectAt n` names if that cycle is
active. -/
def Step (n : ℕ) (f : ℕ → Point X) (w : Point X) : Prop :=
  (∀ i < n, (f i).x ≠ w.x) ∧
  (∀ i < n, w.mark i = true → R.L (f i).x w.x = lower t s) ∧
  (∀ i < n, ∀ j < n, w.mark i = true → w.mark j = true → edgeMark f i j = false) ∧
  ∀ i j a b, CycleCode.defectAt n = (i, j, a, b) → Active R s n f i j a b →
    color t (R.L (f i).x w.x) (w.mark i) = a ∧ color t (R.L w.x (f j).x) (w.mark j) = b

theorem Step.congr {f g : ℕ → Point X} {n : ℕ} {w : Point X} (hfg : ∀ l < n, f l = g l)
    (h : Step R s n f w) : Step R s n g w := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun i hi => hfg i hi ▸ h₁ i hi, fun i hi => hfg i hi ▸ h₂ i hi,
    fun i hi j hj => edgeMark_congr hfg hi hj ▸ h₃ i hi j hj, fun i j a b hd ha => ?_⟩
  obtain ⟨hi, hj, ha⟩ := ha
  rw [← label_congr R hfg hi hj, ← hfg i hi, ← hfg j hj, ← edgeMark_congr hfg hi hj] at ha
  rw [← hfg i hi, ← hfg j hj]
  exact h₄ i j a b hd ⟨hi, hj, ha⟩

section

variable {R} {s} {f : ℕ → Point X} (H : ∀ n, Step R s n f (f n))
include H

theorem injective : Function.Injective fun i => (f i).x := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e ((H j).1 i h)
  · exact h
  · exact absurd e.symm ((H i).1 j h)

theorem L_of_edgeMark (hB : (C.erase t).Lawful) (hs : (C.erase t).conv (lower t s) = lower t s)
    {i j : ℕ} (hm : edgeMark f i j = true) : R.L (f i).x (f j).x = lower t s := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [edgeMark_of_lt f h] at hm
    exact (H j).2.1 i h hm
  · simp [edgeMark] at hm
  · rw [edgeMark_comm, edgeMark_of_lt f h] at hm
    rw [R.L_conv hB, (H i).2.1 j h hm, hs]

/-- No three edges labelled `t` form a triangle. -/
theorem not_edgeMark_triangle {i j k : ℕ} (hij : edgeMark f i j = true)
    (hjk : edgeMark f j k = true) (hik : edgeMark f i k = true) : False := by
  have last {u v w : ℕ} (hu : u < w) (hv : v < w) (huv : edgeMark f u v = true)
      (hvw : edgeMark f v w = true) (huw : edgeMark f u w = true) : False := by
    rw [edgeMark_of_lt f hv] at hvw
    rw [edgeMark_of_lt f hu] at huw
    exact Bool.false_ne_true (((H w).2.2.1 u hu v hv huw hvw).symm.trans huv)
  have hne {u v : ℕ} (huv : edgeMark f u v = true) : u ≠ v := by
    rintro rfl
    simp [edgeMark] at huv
  have := hne hij
  have := hne hjk
  have := hne hik
  rw [edgeMark_comm] at hij hjk hik
  rcases Nat.lt_or_gt_of_ne (hne hik) with h₁ | h₁ <;>
    rcases Nat.lt_or_gt_of_ne (hne hjk) with h₂ | h₂ <;>
    rcases Nat.lt_or_gt_of_ne (hne hij) with h₃ | h₃
  all_goals first
    | exact last (by omega : i < k) (by omega : j < k) (by rwa [edgeMark_comm])
        (by rwa [edgeMark_comm]) (by rwa [edgeMark_comm])
    | exact last (by omega : i < j) (by omega : k < j) (by rwa [edgeMark_comm])
        hjk (by rwa [edgeMark_comm])
    | exact last (by omega : j < i) (by omega : k < i) (by rwa [edgeMark_comm]) hik hij

end

variable [Nonempty X] {s}

theorem exists_step (hC : C.Lawful) (h : C.IsTriangleFreeSplit t s) (hR : R.HasFreshWitnesses)
    (n : ℕ) (f : ℕ → Point X) : ∃ w, Step R s n f w := by
  classical
  have hB := h.lawful hC
  have hst := h.2.2.2.2.1
  obtain ⟨i, j, a, b, hd⟩ : ∃ i j a b, CycleCode.defectAt n = (i, j, a, b) := ⟨_, _, _, _, rfl⟩
  by_cases hA : Active R s n f i j a b
  · obtain ⟨hi, hj, ha, ha', hb, hb', hcyc, hm⟩ := hA
    have hlt := R.lt (f i).x (f j).x
    have hlab : label R f i j < C.k := by
      unfold label color
      split_ifs
      · exact h.2.1
      · exact lift_lt h.2.1 hlt
    have hc := h.erase_cyc_proj hC ha' hb' hlab hcyc
    rw [label, proj_color hm] at hc
    have hp {c : ℕ} (hc₀ : 0 < c) (hc : c < C.k) : 0 < proj t s c ∧ proj t s c < C.k - 1 := by
      have hu : 0 < unsplit t s c ∧ unsplit t s c < C.k := by
        unfold unsplit
        split_ifs
        · exact ⟨h.2.2.1, h.2.2.2.1⟩
        · exact ⟨hc₀, hc⟩
      exact ⟨lower_pos h.1 hu.1 (unsplit_ne hst c), lower_lt h.2.1 hu.2 (unsplit_ne hst c)⟩
    obtain ⟨z, hz, za, zb⟩ := hR (fun l => (f l).x) n _ _ _ _ (hp ha ha').1 (hp ha ha').2
      (hp hb hb').1 (hp hb hb').2 hc
    have hpt : proj t s t = lower t s := by simp [proj, unsplit]
    have hdiag : i = j → (a = t ↔ b = t) := by
      rintro rfl
      rw [label, (R.eq_zero_iff _ _).mpr rfl, edgeMark_self] at hcyc
      have hba := (hC.cyc_zero ha' hb').mp (by simpa [color, lift, h.1] using hcyc)
      constructor
      · rintro rfl
        rw [hba, h.2.2.2.2.2.1]
      · rintro rfl
        rw [← hC.conv_conv ha', ← hba, h.2.2.2.2.2.1]
    let mark (l : ℕ) : Bool := decide ((l = i ∧ a = t) ∨ (l = j ∧ b = t))
    have mi : mark i = true ↔ a = t := by
      simp only [mark, decide_eq_true_eq, true_and]
      exact ⟨fun h' => h'.elim id fun w => (hdiag w.1).mpr w.2, Or.inl⟩
    have mj : mark j = true ↔ b = t := by
      simp only [mark, decide_eq_true_eq, true_and]
      exact ⟨fun h' => h'.elim (fun w => (hdiag w.1.symm).mp w.2) id, Or.inr⟩
    have hno : a = t → b = t → edgeMark f i j = false := by
      rintro rfl rfl
      cases e : edgeMark f i j
      · rfl
      · rw [label, e] at hcyc
        exact absurd ⟨rfl, rfl, rfl⟩ ((h.2.2.2.2.2.2.2 _ ha' _ hb' _ h.2.1 ha ha ha).mp
          (by simpa [color] using hcyc)).2
    refine ⟨⟨z, mark⟩, hz, fun l _ hl => ?_, fun k _ l _ hk hl => ?_, fun i' j' a' b' hd' _ => ?_⟩
    · rcases of_decide_eq_true hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [za, hpt]
      · rw [R.L_conv hB, zb, hpt, h.erase_conv_lower_s hC]
    · rcases of_decide_eq_true hk with ⟨rfl, hka⟩ | ⟨rfl, hkb⟩ <;>
        rcases of_decide_eq_true hl with ⟨rfl, hla⟩ | ⟨rfl, hlb⟩
      · exact edgeMark_self f _
      · exact hno hka hlb
      · rw [edgeMark_comm]
        exact hno hla hkb
      · exact edgeMark_self f _
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ a = a' ∧ b = b' := by
        simpa using hd.symm.trans hd'
      exact ⟨by rw [za]; exact color_proj hst mi, by rw [zb]; exact color_proj hst mj⟩
  · have hs := h.lower_s_lt
    have hcyc := hB.cyc_conv_self hs
    rw [h.erase_conv_lower_s hC, ← R.L_self (Classical.arbitrary X)] at hcyc
    obtain ⟨z, hz, -⟩ := hR (fun l => (f l).x) n _ _ _ _ (lower_pos h.1 h.2.2.1 hst) hs
      (lower_pos h.1 h.2.2.1 hst) hs hcyc
    refine ⟨⟨z, fun _ => false⟩, hz, by simp, by simp, fun i' j' a' b' hd' ha => ?_⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ a = a' ∧ b = b' := by
      simpa using hd.symm.trans hd'
    exact absurd ha hA

variable (P : ∀ n (f : ℕ → Point X), ∃ w, Step R s n f w)

/-- The first `n` points of the sequence, and then arbitrary points. -/
noncomputable def prefixSeq : ℕ → ℕ → Point X
  | 0 => fun _ => ⟨Classical.arbitrary X, fun _ => false⟩
  | n + 1 => Function.update (prefixSeq n) n (P n (prefixSeq n)).choose

/-- The sequence of points: each point is a valid next point after the earlier ones. -/
noncomputable def seq (i : ℕ) : Point X := prefixSeq R P (i + 1) i

theorem prefixSeq_eq {n i : ℕ} (h : i < n) : prefixSeq R P n i = seq R P i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst e
      rfl
    · rw [prefixSeq, Function.update_of_ne e]
      exact ih (by omega)

theorem step_seq (n : ℕ) : Step R s n (seq R P) (seq R P n) := by
  apply Step.congr R s fun i hi => prefixSeq_eq R P hi
  unfold seq
  rw [prefixSeq, Function.update_self]
  exact (P n (prefixSeq R P n)).choose_spec

end TriangleFreeSplit

namespace TriangleFreeSplit

open CycleCode

variable {C : CycleCode} {t s : ℕ} {X : Type*} [Nonempty X] (hC : C.Lawful)
  (h : C.IsTriangleFreeSplit t s) (R : (C.erase t).Rep X) (hR : R.HasFreshWitnesses)

/-- The representation of a triangle-free split `C` on the natural numbers, from a representation
of the merged structure with fresh witnesses. -/
noncomputable def rep : C.Rep ℕ := by
  have hB := h.lawful hC
  have hst := h.2.2.2.2.1
  have hs := h.erase_conv_lower_s hC
  let f := seq R (exists_step R hC h hR)
  have H (n : ℕ) : Step R s n f (f n) := step_seq R _ n
  have hlift (i j : ℕ) : unsplit t s (label R f i j) = lift t (R.L (f i).x (f j).x) :=
    unsplit_color hst (L_of_edgeMark H hB hs)
  have hlt (i j : ℕ) : label R f i j < C.k := by
    unfold label color
    split_ifs
    · exact h.2.1
    · exact lift_lt h.2.1 (R.lt _ _)
  have hzero (i j : ℕ) : label R f i j = 0 ↔ i = j := by
    constructor
    · intro e
      have e' := congrArg (unsplit t s) e
      rw [hlift, show unsplit t s 0 = 0 by simp [unsplit, h.1.ne], lift_eq_zero_iff h.1] at e'
      exact injective H ((R.eq_zero_iff _ _).mp e')
    · rintro rfl
      simp [label, edgeMark_self, color, R.L_self, lift, h.1]
  have hconv (i j : ℕ) : label R f j i = C.conv (label R f i j) := by
    unfold label
    rw [edgeMark_comm f j i]
    cases e : edgeMark f i j
    · simp only [color, Bool.false_eq_true, ↓reduceIte]
      rw [R.L_conv hB, h.lift_conv hC (R.lt _ _)]
    · exact h.2.2.2.2.2.1.symm
  refine ⟨label R f, hlt, hzero, fun x y z => ?_, fun i j a b ha hb hcyc => ?_⟩
  · by_cases hxz : x = z
    · subst hxz
      rw [(hzero x x).mpr rfl]
      exact (hC.cyc_zero_left (hlt _ _) (hlt _ _)).mpr rfl
    by_cases hzy : z = y
    · subst hzy
      rw [(hzero z z).mpr rfl]
      exact (hC.cyc_zero_right (hlt _ _) (hlt _ _)).mpr rfl
    by_cases hxy : x = y
    · subst hxy
      rw [(hzero x x).mpr rfl]
      exact (hC.cyc_zero (hlt _ _) (hlt _ _)).mpr (hconv x z)
    have hpos {i j : ℕ} (hij : i ≠ j) : 0 < label R f i j :=
      Nat.pos_of_ne_zero fun e => hij ((hzero i j).mp e)
    refine (h.2.2.2.2.2.2.2 _ (hlt x z) _ (hlt z y) _ (hlt x y) (hpos hxz) (hpos hzy)
      (hpos hxy)).mpr ⟨?_, ?_⟩
    · rw [hlift, hlift, hlift, ← erase_cyc (R.lt _ _) (R.lt _ _) (R.lt _ _)]
      exact R.cyc _ _ _
    · rintro ⟨e₁, e₂, e₃⟩
      have hm {i j : ℕ} (e : label R f i j = t) : edgeMark f i j = true := by
        by_contra hm
        simp only [label, color, hm, ↓reduceIte] at e
        exact lift_ne _ e
      exact not_edgeMark_triangle H (hm e₁) (hm e₂) (hm e₃)
  · rcases Nat.eq_zero_or_pos a with rfl | ha₀
    · exact ⟨i, (hzero i i).mpr rfl, (hC.cyc_zero_left hb (hlt i j)).mp hcyc⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb₀
    · exact ⟨j, (hC.cyc_zero_right ha (hlt i j)).mp hcyc, (hzero j j).mpr rfl⟩
    let n := Nat.pair (Nat.pair (Nat.pair i j) (Nat.pair a b)) (max i j + 1)
    have hn : max i j < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.right_le_pair _ _)
    have hin : i < n := lt_of_le_of_lt (le_max_left _ _) hn
    have hjn : j < n := lt_of_le_of_lt (le_max_right _ _) hn
    have hw := (H n).2.2.2 i j a b (by simp [CycleCode.defectAt, n])
      ⟨hin, hjn, ha₀, ha, hb₀, hb, hcyc, L_of_edgeMark H hB hs⟩
    refine ⟨n, ?_, ?_⟩
    · rw [label, edgeMark_of_lt f hin]
      exact hw.1
    · rw [label, edgeMark_comm, edgeMark_of_lt f hjn]
      exact hw.2

end TriangleFreeSplit

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when it is a triangle-free split of the
atom `t` from the atom `u` (`CycleCode.IsTriangleFreeSplit`) and the structure without `t` has a
valuation colouring with period `m` and digits modulo `p`, given as the list of the rows `r < m`
of the codes of `col r d` for `d < p`, as in `IntegralAtom.representable_of_valuation`. -/
theorem representable_of_triangleFreeSplit {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (t u m p : ℕ) [NeZero p]
    (rows : List (List ℕ)) (h : decide ((cycleCode g).IsTriangleFreeSplit t u) = true)
    (hv : ((cycleCode g).erase t).checkValuation m p (fun r d => (rows.getD r []).getD d 0) =
      true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  have hC := (cycleCodeSound g).lawful
  have h := of_decide_eq_true h
  have hB := h.lawful hC
  exact (cycleCodeSound g).representable_iff.mpr ⟨ℕ, inferInstance,
    ⟨TriangleFreeSplit.rep hC h _ (CycleCode.valuationRep_hasFreshWitnesses hB
      (CycleCode.isValuation_of_checkValuation hv))⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
