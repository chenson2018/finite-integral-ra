/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import CslibFrontier.Foundations.RelationAlgebra.Game
public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Coded atom structures

To check certificates of representability and of non-representability by kernel computation, an
atom structure with a single identity atom is coded by natural numbers: the atoms are the numbers
below `k`, the identity atom is `0`, and the cycles are the bits of a single number.

* `CycleCode` is such a coded atom structure, and `CycleCode.Rep` is a saturated network
  (`Cslib.RelationAlgebra.AtomicNetwork.Saturated`) in coded form.
* `CycleCode.Sound` relates a code to an atom structure, and
  `CycleCode.Sound.representable_iff` says that the complex algebra is representable exactly when
  the code has a `Rep` on a nonempty type.
* `IntegralAtom.cycleCode` is the code of `IntegralAtom.ofCycles`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

/-- An atom structure with a single identity atom, coded by natural numbers. -/
structure CycleCode where
  /-- The number of atoms. The atoms are the numbers below `k`, and `0` is the identity atom. -/
  k : ℕ
  /-- The converse of an atom. -/
  conv : ℕ → ℕ
  /-- The cycles: `(a, b, c)` is a cycle when bit `(a * k + b) * k + c` is set. -/
  mask : ℕ

namespace CycleCode

variable (C : CycleCode)

/-- Whether `(a, b, c)` is a cycle, that is `c ≤ a * b`. -/
def cyc (a b c : ℕ) : Bool := C.mask.testBit ((a * C.k + b) * C.k + c)

/-- The properties of a code that correspond to `LawfulAtomStructure`, apart from
associativity. -/
structure Lawful : Prop where
  pos : 0 < C.k
  conv_lt {a : ℕ} : a < C.k → C.conv a < C.k
  conv_conv {a : ℕ} : a < C.k → C.conv (C.conv a) = a
  cyc_zero_right {a c : ℕ} : a < C.k → c < C.k → (C.cyc a 0 c = true ↔ c = a)
  cyc_zero_left {b c : ℕ} : b < C.k → c < C.k → (C.cyc 0 b c = true ↔ c = b)
  cyc_zero {a b : ℕ} : a < C.k → b < C.k → (C.cyc a b 0 = true ↔ b = C.conv a)
  cyc_left {a b c : ℕ} : a < C.k → b < C.k → c < C.k → C.cyc a b c = true →
    C.cyc (C.conv a) c b = true
  cyc_conv {a b c : ℕ} : a < C.k → b < C.k → c < C.k → C.cyc a b c = true →
    C.cyc (C.conv b) (C.conv a) (C.conv c) = true

/-- A saturated network in coded form: a labelling of the pairs of points of `X` by atoms in which
the identity atom labels exactly the loops, every triangle is a cycle, and every cycle on a pair
of points is witnessed by a third point. -/
structure Rep (X : Type*) where
  /-- The atom labelling a pair of points. -/
  L : X → X → ℕ
  lt (x y : X) : L x y < C.k
  eq_zero_iff (x y : X) : L x y = 0 ↔ x = y
  cyc (x y z : X) : C.cyc (L x z) (L z y) (L x y) = true
  wit (x y : X) (a b : ℕ) : a < C.k → b < C.k → C.cyc a b (L x y) = true →
    ∃ z, L x z = a ∧ L z y = b

variable {C}

namespace Lawful

variable (hC : C.Lawful)
include hC

theorem conv_zero : C.conv 0 = 0 :=
  ((hC.cyc_zero hC.pos hC.pos).mp ((hC.cyc_zero_left hC.pos hC.pos).mpr rfl)).symm

theorem conv_eq_zero_iff {a : ℕ} (ha : a < C.k) : C.conv a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [← hC.conv_conv ha, h, hC.conv_zero]
  · rintro rfl
    exact hC.conv_zero

theorem cyc_conv_self {a : ℕ} (ha : a < C.k) : C.cyc a (C.conv a) 0 = true :=
  (hC.cyc_zero ha (hC.conv_lt ha)).mpr rfl

/-- The right rotation of a cycle. -/
theorem cyc_right {a b c : ℕ} (ha : a < C.k) (hb : b < C.k) (hc : c < C.k)
    (h : C.cyc a b c = true) : C.cyc c (C.conv b) a = true := by
  have h₁ := hC.cyc_conv ha hb hc h
  have h₂ := hC.cyc_left (hC.conv_lt hb) (hC.conv_lt ha) (hC.conv_lt hc) h₁
  rw [hC.conv_conv hb] at h₂
  have h₃ := hC.cyc_conv hb (hC.conv_lt hc) (hC.conv_lt ha) h₂
  rwa [hC.conv_conv hc, hC.conv_conv ha] at h₃

end Lawful

namespace Rep

variable {X : Type*} (R : C.Rep X)

theorem L_self (x : X) : R.L x x = 0 := (R.eq_zero_iff x x).mpr rfl

theorem L_conv (hC : C.Lawful) (x y : X) : R.L y x = C.conv (R.L x y) := by
  have h := R.cyc x x y
  rw [R.L_self] at h
  exact (hC.cyc_zero (R.lt x y) (R.lt y x)).mp h

end Rep

/-- A code `C` is sound for an atom structure `A` when it is a faithful coding of `A`. -/
structure Sound (C : CycleCode) {α : Type} (A : AtomStructure α) where
  /-- The code of an atom. -/
  enc : α → ℕ
  /-- The atom with a given code. -/
  dec : ℕ → α
  dec_enc (a : α) : dec (enc a) = a
  enc_dec (i : ℕ) : i < C.k → enc (dec i) = i
  enc_lt (a : α) : enc a < C.k
  enc_eq_zero_iff (a : α) : enc a = 0 ↔ a ∈ A.id
  enc_conv (a : α) : enc (A.conv a) = C.conv (enc a)
  cyc_iff (a b c : α) : C.cyc (enc a) (enc b) (enc c) = true ↔ (a, b, c) ∈ A.cycles

namespace Sound

variable {α : Type} {A : AtomStructure α} (S : C.Sound A)
include S

theorem enc_injective : Function.Injective S.enc :=
  Function.LeftInverse.injective S.dec_enc

theorem exists_enc_eq {i : ℕ} (hi : i < C.k) : ∃ a, S.enc a = i := ⟨_, S.enc_dec i hi⟩

theorem pos : 0 < C.k := Nat.zero_lt_of_lt (S.enc_lt (S.dec 0))

theorem enc_dec_zero : S.enc (S.dec 0) = 0 := S.enc_dec 0 S.pos

theorem id_eq : A.id = {S.dec 0} := by
  ext a
  rw [← S.enc_eq_zero_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [← S.dec_enc a, h]
  · rintro rfl
    exact S.enc_dec_zero

theorem dec_zero_mem_id : S.dec 0 ∈ A.id := (S.enc_eq_zero_iff _).mp S.enc_dec_zero

theorem finite : Finite α :=
  Finite.of_injective (fun a => (⟨S.enc a, S.enc_lt a⟩ : Fin C.k))
    fun _ _ h => S.enc_injective congr(($h).val)

theorem lawful [LawfulAtomStructure A] : C.Lawful where
  pos := S.pos
  conv_lt ha := by
    obtain ⟨a, rfl⟩ := S.exists_enc_eq ha
    exact S.enc_conv a ▸ S.enc_lt _
  conv_conv ha := by
    obtain ⟨a, rfl⟩ := S.exists_enc_eq ha
    rw [← S.enc_conv, ← S.enc_conv, A.conv_conv]
  cyc_zero_right ha hc := by
    obtain ⟨a, rfl⟩ := S.exists_enc_eq ha
    obtain ⟨c, rfl⟩ := S.exists_enc_eq hc
    rw [← S.enc_dec_zero, S.cyc_iff, S.enc_injective.eq_iff]
    constructor
    · exact A.id_cycle_right S.dec_zero_mem_id
    · rintro rfl
      obtain ⟨e, he, h⟩ := A.exists_id_cycle_right c
      rw [S.id_eq] at he
      exact he ▸ h
  cyc_zero_left hb hc := by
    obtain ⟨b, rfl⟩ := S.exists_enc_eq hb
    obtain ⟨c, rfl⟩ := S.exists_enc_eq hc
    rw [← S.enc_dec_zero, S.cyc_iff, S.enc_injective.eq_iff]
    constructor
    · exact A.id_cycle_left S.dec_zero_mem_id
    · rintro rfl
      obtain ⟨e, he, h⟩ := A.exists_id_cycle_left c
      rw [S.id_eq] at he
      exact he ▸ h
  cyc_zero ha hb := by
    obtain ⟨a, rfl⟩ := S.exists_enc_eq ha
    obtain ⟨b, rfl⟩ := S.exists_enc_eq hb
    rw [← S.enc_dec_zero, S.cyc_iff, ← S.enc_conv, S.enc_injective.eq_iff]
    constructor
    · exact fun h => A.id_cycle_right S.dec_zero_mem_id (A.cycle_left h)
    · rintro rfl
      obtain ⟨e, he, h⟩ := A.exists_id_cycle_right (A.conv a)
      rw [S.id_eq] at he
      have := A.cycle_left h
      rw [A.conv_conv] at this
      exact he ▸ this
  cyc_left ha hb hc h := by
    obtain ⟨a, rfl⟩ := S.exists_enc_eq ha
    obtain ⟨b, rfl⟩ := S.exists_enc_eq hb
    obtain ⟨c, rfl⟩ := S.exists_enc_eq hc
    rw [← S.enc_conv, S.cyc_iff]
    exact A.cycle_left ((S.cyc_iff a b c).mp h)
  cyc_conv ha hb hc h := by
    obtain ⟨a, rfl⟩ := S.exists_enc_eq ha
    obtain ⟨b, rfl⟩ := S.exists_enc_eq hb
    obtain ⟨c, rfl⟩ := S.exists_enc_eq hc
    rw [← S.enc_conv, ← S.enc_conv, ← S.enc_conv, S.cyc_iff]
    exact A.conv_cycles ((S.cyc_iff a b c).mp h)

/-- A saturated network gives a network in coded form. -/
def repOfNetwork {X : Type*} {N : AtomicNetwork A X} (hN : N.Saturated) : C.Rep X where
  L x y := S.enc (N x y)
  lt _ _ := S.enc_lt _
  eq_zero_iff _ _ := (S.enc_eq_zero_iff _).trans N.label_mem_id
  cyc x y z := (S.cyc_iff _ _ _).mpr (N.label_mem_cycles x z y)
  wit x y a b ha hb h := by
    obtain ⟨a, rfl⟩ := S.exists_enc_eq ha
    obtain ⟨b, rfl⟩ := S.exists_enc_eq hb
    obtain ⟨z, rfl, rfl⟩ := hN ((S.cyc_iff _ _ _).mp h)
    exact ⟨z, rfl, rfl⟩

/-- A network in coded form gives a network. -/
def networkOfRep [LawfulAtomStructure A] {X : Type*} (R : C.Rep X) : AtomicNetwork A X where
  label x y := S.dec (R.L x y)
  label_mem_id {x y} := by
    rw [← S.enc_eq_zero_iff, S.enc_dec _ (R.lt x y)]
    exact R.eq_zero_iff x y
  conv_label x y := S.enc_injective <| by
    rw [S.enc_conv, S.enc_dec _ (R.lt x y), S.enc_dec _ (R.lt y x)]
    exact (R.L_conv S.lawful x y).symm
  label_mem_cycles x y z := by
    rw [← S.cyc_iff, S.enc_dec _ (R.lt _ _), S.enc_dec _ (R.lt _ _), S.enc_dec _ (R.lt _ _)]
    exact R.cyc x z y

theorem networkOfRep_apply [LawfulAtomStructure A] {X : Type*} (R : C.Rep X) (x y : X) :
    S.networkOfRep R x y = S.dec (R.L x y) := rfl

/-- The network of a network in coded form is saturated. -/
theorem saturated_networkOfRep [LawfulAtomStructure A] {X : Type*} (R : C.Rep X) :
    (S.networkOfRep R).Saturated := by
  intro x y a b h
  rw [← S.cyc_iff, networkOfRep_apply, S.enc_dec _ (R.lt x y)] at h
  obtain ⟨z, hz₁, hz₂⟩ := R.wit x y _ _ (S.enc_lt a) (S.enc_lt b) h
  exact ⟨z, by rw [networkOfRep_apply, hz₁, S.dec_enc], by rw [networkOfRep_apply, hz₂, S.dec_enc]⟩

/-- The complex algebra of an atom structure with a sound code is representable exactly when the
code has a network on a nonempty type. Both directions go through the representation game
(`representable_complexAlgebra_iff`): ∃ has a winning strategy exactly when every atom labels an
edge of a saturated network, and with a single identity atom every atom labels an edge of every
saturated network on a nonempty type. -/
theorem representable_iff [LawfulAtomStructure A] :
    Representable (ComplexAlgebra A) ↔ ∃ (X : Type) (_ : Nonempty X), Nonempty (C.Rep X) := by
  have := S.finite
  constructor
  · intro h
    obtain ⟨X, N, hN, x, -⟩ :=
      ((representable_complexAlgebra_iff A).mp h).exists_saturated (S.dec 0)
    exact ⟨X, ⟨x⟩, ⟨S.repOfNetwork hN⟩⟩
  · rintro ⟨X, ⟨x⟩, ⟨R⟩⟩
    have hC := S.lawful
    refine (AtomStructure.HasWinningStrategy.of_saturated fun a =>
      ⟨X, S.networkOfRep R, S.saturated_networkOfRep R, ?_⟩).representable
    have ha := S.enc_lt a
    obtain ⟨z, -, hz⟩ := R.wit x x (C.conv (S.enc a)) (S.enc a) (hC.conv_lt ha) ha
      (by rw [R.L_self]; exact (hC.cyc_zero (hC.conv_lt ha) ha).mpr (hC.conv_conv ha).symm)
    exact ⟨z, x, by rw [networkOfRep_apply, hz, S.dec_enc]⟩

end Sound

/-- The number whose bit `i` is `f i` for `i < m`. -/
def bits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => bits f m ||| ((f m).toNat <<< m)

theorem testBit_bits (f : ℕ → Bool) (m i : ℕ) :
    (bits f m).testBit i = (decide (i < m) && f i) := by
  induction m with
  | zero => simp [bits]
  | succ m ih =>
    rw [bits, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
    rcases Nat.lt_trichotomy i m with h | rfl | h
    · have h₁ : ¬ i ≥ m := by omega
      have h₂ : i < m + 1 := by omega
      simp [h, h₁, h₂]
    · cases f i <;> simp
    · have h₁ : ¬ i < m := by omega
      have h₂ : ¬ i < m + 1 := by omega
      have h₃ : Nat.testBit 1 (i - m) = false := by
        rw [← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]
        omega
      cases f m <;> simp [h₁, h₂, h₃]

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The code of an atom: the identity atom, then the symmetric atoms, then the nonsymmetric atoms
with each atom followed by its converse. -/
def code : IntegralAtom (Fin s) (Fin n) → ℕ
  | one => 0
  | symm i => 1 + i
  | nsymm j d => 1 + s + 2 * j + d.toNat

/-- The atom with a given code. -/
def decode (s n c : ℕ) : IntegralAtom (Fin s) (Fin n) :=
  if c = 0 then one
  else if h : c - 1 < s then symm ⟨c - 1, h⟩
  else if h : (c - 1 - s) / 2 < n then nsymm ⟨(c - 1 - s) / 2, h⟩ ((c - 1 - s) % 2 == 1)
  else one

/-- The converse of an atom, on codes. -/
def convCode (s c : ℕ) : ℕ := if c ≤ s then c else if (c - s) % 2 = 1 then c + 1 else c - 1

theorem code_lt (a : IntegralAtom (Fin s) (Fin n)) : code a < 1 + s + 2 * n := by
  cases a with
  | one => simp [code]
  | symm i => simp [code]; omega
  | nsymm j d =>
    have := j.isLt
    cases d <;> simp only [code, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem decode_code (a : IntegralAtom (Fin s) (Fin n)) : decode s n (code a) = a := by
  cases a with
  | one => simp [code, decode]
  | symm i => simp [code, decode]
  | nsymm j d =>
    have h₁ : ¬ (1 + s + 2 * (j : ℕ) + d.toNat - 1 < s) := by omega
    have h₂ : (1 + s + 2 * (j : ℕ) + d.toNat - 1 - s) / 2 = j := by cases d <;> simp <;> omega
    have h₃ : ((1 + s + 2 * (j : ℕ) + d.toNat - 1 - s) % 2 == 1) = d := by
      cases d <;> simp <;> omega
    change decode s n (1 + s + 2 * (j : ℕ) + d.toNat) = _
    unfold decode
    split_ifs with h₄ h₅
    · omega
    · rw [nsymm.injEq]
      exact ⟨Fin.ext h₂, h₃⟩
    · exact absurd (by rw [h₂]; exact j.isLt) h₅

theorem code_decode {c : ℕ} (hc : c < 1 + s + 2 * n) :
    code (decode s n c : IntegralAtom (Fin s) (Fin n)) = c := by
  unfold decode
  split_ifs with h₀ h₁ h₂
  · simp [code, h₀]
  · simp [code]; omega
  · simp only [code]
    rcases Nat.mod_two_eq_zero_or_one (c - 1 - s) with h | h <;> simp [h] <;> omega
  · omega

theorem code_eq_zero_iff (a : IntegralAtom (Fin s) (Fin n)) : code a = 0 ↔ a = one := by
  cases a <;> simp [code]

theorem code_conv (a : IntegralAtom (Fin s) (Fin n)) : code (conv a) = convCode s (code a) := by
  cases a with
  | one => simp [code, conv, convCode]
  | symm i =>
    have : 1 + (i : ℕ) ≤ s := by omega
    simp [code, conv, convCode, this]
  | nsymm j d =>
    have h₁ : ¬ (1 + s + 2 * (j : ℕ) + d.toNat ≤ s) := by omega
    cases d
    · have h₂ : (1 + s + 2 * (j : ℕ) + 0 - s) % 2 = 1 := by omega
      simp_all [code, conv, convCode]
    · have h₂ : ¬ ((1 + s + 2 * (j : ℕ) + 1 - s) % 2 = 1) := by omega
      simp_all [code, conv, convCode]

/-- The code of the atom structure `ofCycles g`. -/
def cycleCode (g : Finset (Cycle (Fin s) (Fin n))) : CycleCode where
  k := 1 + s + 2 * n
  conv := convCode s
  mask := CycleCode.bits (fun i =>
    memCycles g (decode s n (i / (1 + s + 2 * n) / (1 + s + 2 * n)))
      (decode s n (i / (1 + s + 2 * n) % (1 + s + 2 * n))) (decode s n (i % (1 + s + 2 * n))))
    ((1 + s + 2 * n) * (1 + s + 2 * n) * (1 + s + 2 * n))

theorem index_lt {a b m k : ℕ} (ha : a < m) (hb : b < k) : a * k + b < m * k :=
  calc a * k + b < a * k + k := by omega
    _ = (a + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ m * k := Nat.mul_le_mul_right k ha

theorem cycleCode_cyc (g : Finset (Cycle (Fin s) (Fin n))) (a b c : IntegralAtom (Fin s) (Fin n)) :
    (cycleCode g).cyc (code a) (code b) (code c) = memCycles g a b c := by
  have hk : 0 < 1 + s + 2 * n := by omega
  have ha := code_lt a
  have hb := code_lt b
  have hc := code_lt c
  have hlt := index_lt (index_lt ha hb) hc
  simp only [CycleCode.cyc, cycleCode, CycleCode.testBit_bits, hlt, decide_true, Bool.true_and]
  rw [Nat.add_comm _ (code c), Nat.add_mul_div_right _ _ hk, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, Nat.zero_add, Nat.add_comm _ (code b),
    Nat.add_mul_div_right _ _ hk, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hb,
    Nat.mod_eq_of_lt hb, Nat.zero_add, decode_code, decode_code, decode_code]

/-- The code of `ofCycles g` is sound. -/
def cycleCodeSound (g : Finset (Cycle (Fin s) (Fin n))) :
    (cycleCode g).Sound (ofCycles (g : Set (Cycle (Fin s) (Fin n)))) where
  enc := code
  dec := decode s n
  dec_enc := decode_code
  enc_dec _ := code_decode
  enc_lt := code_lt
  enc_eq_zero_iff := code_eq_zero_iff
  enc_conv := code_conv
  cyc_iff a b c := by
    rw [cycleCode_cyc, memCycles_iff]
    rfl

end IntegralAtom

end Cslib.RelationAlgebra
