/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Game
public import Solution.Theory.RA1042.Basic

@[expose] public section

namespace RACatalog.S2N1.RA1042

open Cslib.RelationAlgebra

namespace Chart

variable {V : Type} (C : Chart V)

theorem label_lt (x y : V) : C.label x y < code.k := by
  unfold label
  split_ifs <;> decide +kernel

theorem label_eq_zero_iff (x y : V) : C.label x y = 0 ↔ x = y := by
  unfold label
  split_ifs <;> simp_all

theorem label_conv (x y : V) : C.label y x = code.conv (C.label x y) := by
  unfold label
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl]
    rfl
  rw [ite_eq_right (Ne.symm he), ite_eq_right he]
  by_cases hc : C.cls x = C.cls y
  · rw [ite_eq_left hc.symm, ite_eq_left hc]
    rfl
  rw [ite_eq_right (Ne.symm hc), ite_eq_right hc]
  by_cases h : C.arr x y
  · rw [ite_eq_right (C.asymm h), ite_eq_left h, ite_eq_left h]
    rfl
  rw [ite_eq_right h, ite_eq_right h]
  split_ifs <;> rfl

private theorem label_info (x y : V) :
    (C.label x y = 2 → C.cls x = C.cls y) ∧
    (C.label x y = 3 → C.arr x y) ∧
    (C.label x y = 4 → C.arr y x) ∧
    (C.label x y = 1 → C.Neutral x y) := by
  unfold label
  split_ifs <;> simp_all [Neutral]

private def checks (a b c : ℕ) : Prop :=
  (a = 0 → c = code.conv b) ∧
  (a = 2 → b = 2 → c = 0 ∨ c = 2) ∧
  (a = 3 → c = 4 → b ≠ 1) ∧
  (a = 3 → b = 3 → c ≠ 3) ∧
  (a = 4 → b = 4 → c ≠ 4)

private theorem label_checks (x y z : V) :
    checks (C.label x y) (C.label y z) (C.label z x) := by
  obtain ⟨hxy₂, hxy₃, hxy₄, -⟩ := C.label_info x y
  obtain ⟨hyz₂, hyz₃, hyz₄, hyz₁⟩ := C.label_info y z
  obtain ⟨-, hzx₃, hzx₄, -⟩ := C.label_info z x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [(C.label_eq_zero_iff x y).mp h, C.label_conv y z]
  · intro h k
    have hc := ((hxy₂ h).trans (hyz₂ k)).symm
    unfold label
    split_ifs <;> simp_all
  · intro h k l
    obtain ⟨hne, h₁, h₂⟩ := hyz₁ l
    exact (C.fork (hxy₃ h) (hzx₄ k) hne).elim h₁ h₂
  · exact fun h k l => C.acyc (hxy₃ h) (hyz₃ k) (hzx₃ l)
  · exact fun h k l => C.acyc (hyz₄ k) (hxy₄ h) (hzx₄ l)

private instance (a b c : ℕ) : Decidable (checks a b c) := by
  unfold checks
  infer_instance

private theorem cyc_of_checks : ∀ a b c : Fin 5,
    checks a b c → checks b c a → checks c a b → code.cyc a b (code.conv c) = true := by
  decide +kernel

theorem label_cyc (x y z : V) :
    code.cyc (C.label x z) (C.label z y) (C.label x y) = true := by
  have h := cyc_of_checks ⟨_, C.label_lt x z⟩ ⟨_, C.label_lt z y⟩ ⟨_, C.label_lt y x⟩
    (C.label_checks x z y) (C.label_checks z y x) (C.label_checks y x z)
  rwa [C.label_conv y x]

end Chart

private def Realized (n : ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (C : Chart V) (u : ℕ → V), C.Good ∧
    (∀ {x y}, x < n → y < n → u x = u y → x = y) ∧
    ∀ x y, N x y = C.label (u x) (u y)

private theorem Realized.isNet {n N} (hN : Realized n N) : code.IsNet n N := by
  obtain ⟨V, _, C, u, _, hu, hNu⟩ := hN
  refine ⟨?_, ?_, ?_⟩
  · intro x y _ _
    rw [hNu]
    exact C.label_lt _ _
  · intro x y hx hy
    rw [hNu, C.label_eq_zero_iff]
    exact ⟨hu hx hy, congrArg u⟩
  · intro x y z _ _ _
    rw [hNu, hNu, hNu]
    exact C.label_cyc _ _ _

theorem representable_of_canExtend (h : CanExtend)
    (start : ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (C : Chart V), C.Good) :
    Representable (ComplexAlgebra ra1042) := by
  refine sound.representable_iff.mpr <|
    CycleCode.exists_rep_of_nets sound.lawful Realized ?_ Realized.isNet ?_
  · obtain ⟨V, hV, ⟨x⟩, C, hC⟩ := start
    exact ⟨1, fun _ _ => C.label x x,
      ⟨V, hV, C, fun _ => x, hC, fun _ _ => by omega, fun _ _ => rfl⟩, Nat.one_pos⟩
  intro n N hN i j a b hi hj ha hb hab
  by_cases hw : ∃ z < n, N i z = a ∧ N z j = b
  · exact ⟨n, N, hN, le_rfl, fun _ _ _ _ => rfl, hw⟩
  obtain ⟨V, hV, C, u, hC, hu, hNu⟩ := hN
  rw [hNu] at hab
  obtain ⟨W, hW, D, f, hf, hD, z, hz₁, hz₂⟩ :=
    h C hC (u i) (u j) ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hnew : ∀ p < n, f (u p) ≠ z := by
    intro p hp he
    apply hw
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hNu, ← hf.label, he]
      exact hz₁
    · rw [hNu, ← hf.label, he]
      exact hz₂
  let v := fun p => if p < n then f (u p) else z
  have hv {p : ℕ} (hp : p < n) : v p = f (u p) := ite_eq_left hp
  have hvn : v n = z := ite_eq_right (lt_irrefl n)
  refine ⟨n + 1, fun x y => D.label (v x) (v y),
    ⟨W, hW, D, v, hD, ?_, fun _ _ => rfl⟩, n.le_succ, ?_, n, n.lt_succ_self, ?_, ?_⟩
  · intro p q hp hq he
    unfold v at he
    split_ifs at he with hp' hq'
    · exact hu hp' hq' (hf.inj he)
    · exact (hnew p hp' he).elim
    · exact (hnew q ‹q < n› he.symm).elim
    · omega
  · intro x hx y hy
    simp only [hv hx, hv hy, hf.label, hNu]
  · simpa only [hv hi, hvn] using hz₁
  · simpa only [hvn, hv hj] using hz₂

end RACatalog.S2N1.RA1042
