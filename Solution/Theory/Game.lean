/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode

/-!
# The representation game on coded atom structures

A coded atom structure `C` is an atom structure on the numbers below `C.k`
(`CycleCode.atomStructure`), and a finite network in coded form (`CycleCode.IsNet`) is a position
of the representation game on it (`CycleCode.IsNet.network`). So a class of coded finite networks
in which every cycle on a pair of points has a witness in a network of the class that extends the
given one is a winning strategy for ∃, and a play in which ∀ makes every move gives a
representation: `CycleCode.exists_rep_of_nets`. The construction of the limit is that of
`Cslib.RelationAlgebra.AtomStructure.HasWinningStrategy.exists_saturated`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

variable (C : CycleCode)

/-- A network on the points below `n`. -/
structure IsNet (n : ℕ) (N : ℕ → ℕ → ℕ) : Prop where
  lt {x y : ℕ} : x < n → y < n → N x y < C.k
  eq_zero_iff {x y : ℕ} : x < n → y < n → (N x y = 0 ↔ x = y)
  cyc {x y z : ℕ} : x < n → y < n → z < n → C.cyc (N x z) (N z y) (N x y) = true

/-- The atom structure that `C` codes, on the numbers below `C.k`. -/
def atomStructure (hC : C.Lawful) : AtomStructure (Fin C.k) where
  conv a := ⟨C.conv a, hC.conv_lt a.isLt⟩
  id := {a | a.val = 0}
  cycles := {t | C.cyc t.1 t.2.1 t.2.2 = true}

variable {C}

theorem IsNet.self {n : ℕ} {N : ℕ → ℕ → ℕ} (hN : C.IsNet n N) {x : ℕ} (hx : x < n) :
    N x x = 0 := (hN.eq_zero_iff hx hx).mpr rfl

theorem IsNet.pos {n : ℕ} {N : ℕ → ℕ → ℕ} (hN : C.IsNet n N) {x y : ℕ} (hx : x < n) (hy : y < n)
    (hxy : x ≠ y) : 0 < N x y :=
  Nat.pos_of_ne_zero fun h => hxy ((hN.eq_zero_iff hx hy).mp h)

theorem IsNet.conv (hC : C.Lawful) {n : ℕ} {N : ℕ → ℕ → ℕ} (hN : C.IsNet n N) {x y : ℕ}
    (hx : x < n) (hy : y < n) : N y x = C.conv (N x y) := by
  have h := hN.cyc hx hx hy
  rw [hN.self hx] at h
  exact (hC.cyc_zero (hN.lt hx hy) (hN.lt hy hx)).mp h

/-- A network on the points below `n`, as a network of the coded atom structure. -/
def IsNet.network (hC : C.Lawful) {n : ℕ} {N : ℕ → ℕ → ℕ} (hN : C.IsNet n N) :
    AtomicNetwork (C.atomStructure hC) (Fin n) where
  label x y := ⟨N x y, hN.lt x.isLt y.isLt⟩
  label_mem_id {x y} := (hN.eq_zero_iff x.isLt y.isLt).trans Fin.val_inj
  conv_label x y := Fin.ext (hN.conv hC x.isLt y.isLt).symm
  label_mem_cycles x y z := hN.cyc x.isLt z.isLt y.isLt

/-- A saturated network of the coded atom structure, in coded form. -/
def Rep.ofSaturated (hC : C.Lawful) {X : Type*} {N : AtomicNetwork (C.atomStructure hC) X}
    (hN : N.Saturated) : C.Rep X where
  L x y := N x y
  lt x y := (N x y).isLt
  eq_zero_iff _ _ := N.label_mem_id
  cyc x y z := N.label_mem_cycles x z y
  wit x y a b ha hb h :=
    let ⟨z, hz₁, hz₂⟩ := hN (m := x) (n := y) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) h
    ⟨z, congrArg Fin.val hz₁, congrArg Fin.val hz₂⟩

/-- A class of finite networks of a coded atom structure `C` in which every cycle on a pair of
points has a witness in a network of the class that extends the given one gives a representation:
the class is a winning strategy for ∃ in the representation game. -/
theorem exists_rep_of_nets (hC : C.Lawful) (G : ℕ → (ℕ → ℕ → ℕ) → Prop)
    (start : ∃ n N, G n N ∧ 0 < n) (net : ∀ {n N}, G n N → C.IsNet n N)
    (ext : ∀ {n N}, G n N → ∀ {i j a b : ℕ}, i < n → j < n → a < C.k → b < C.k →
      C.cyc a b (N i j) = true → ∃ m M, G m M ∧ n ≤ m ∧ (∀ x < n, ∀ y < n, M x y = N x y) ∧
        ∃ z < m, M i z = a ∧ M z j = b) :
    ∃ (X : Type) (_ : Nonempty X), Nonempty (C.Rep X) := by
  have win : (C.atomStructure hC).HasWinningStrategy := by
    refine AtomStructure.hasWinningStrategy_iff.mpr
      ⟨{P | ∃ N, G P.size N ∧ ∀ x y, (P.network x y : ℕ) = N x y}, fun a => ?_, ?_⟩
    · -- every atom labels an edge to a witness of a cycle on a loop
      obtain ⟨n, N, hG, hn⟩ := start
      have ha := a.isLt
      have hcyc : C.cyc (C.conv a) a (N 0 0) = true := by
        rw [(net hG).self hn]
        exact (hC.cyc_zero (hC.conv_lt ha) ha).mpr (hC.conv_conv ha).symm
      obtain ⟨m, M, hM, hnm, -, z, hz, -, hza⟩ := ext hG hn hn (hC.conv_lt ha) ha hcyc
      exact ⟨⟨m, (net hM).network hC⟩, ⟨M, hM, fun _ _ => rfl⟩, ⟨z, hz⟩, ⟨0, hn.trans_le hnm⟩,
        Fin.ext hza⟩
    · rintro ⟨n, P⟩ ⟨N, hG, hP⟩ ⟨i, j, a, b, hab⟩
      have hab : C.cyc a b (N i j) = true := hP i j ▸ hab
      obtain ⟨m, M, hM, hnm, hMN, z, hz, hza, hzb⟩ := ext hG i.isLt j.isLt a.isLt b.isLt hab
      exact ⟨⟨m, (net hM).network hC⟩, ⟨M, hM, fun _ _ => rfl⟩,
        ⟨hnm, AtomicNetwork.ext fun x y => Fin.ext ((hMN x x.isLt y y.isLt).trans (hP x y).symm)⟩,
        ⟨z, hz⟩, Fin.ext hza, Fin.ext hzb⟩
  obtain ⟨X, N, hN, x, -⟩ := win.exists_saturated ⟨0, hC.pos⟩
  exact ⟨X, ⟨x⟩, ⟨Rep.ofSaturated hC hN⟩⟩

end CycleCode

end Cslib.RelationAlgebra
