/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module
public import Solution.Theory.Network.Table
public import Solution.Theory.Network.Game


@[expose] public section
namespace RACatalog.S2N1.RA1300
open Network

def row (i j : Label) : Nat :=
  match i.val, j.val with
  | 0, _ => 2^j.val
  | 1, 0 => 2
  | 1, 1 => 27
  | 1, 2 => 28
  | 2, 0 => 4
  | 2, 1 => 28
  | 2, 2 => 31
  | 3, 0 => 16
  | 3, 3 => 7
  | 3, 4 => 14
  | 4, 0 => 8
  | 4, 3 => 22
  | 4, 4 => 7
  | _, _ => 30

def packed : Nat := nat_lit 0xffffffffffffffffffffffffffffffffffffffe0ffffffffffffffffffffffffffffffffffffffc0fffffffffffffffffffffffffffffffffffffba0ffffffffffffffffffffffffffffffffffff7b80ffffffffffffffffffffffffffffffffffefff60fffffffffffffffffffffffffffffffffdefff40ffffffffffffffffffffffffffffffffbfeffb20ffffffffffffffffffeffffffffff7f7bdef7b00fffffffffffffffffffffffffffffefffffffde0ffffffffffffffffffffffffffffdefffffffdc0fffffffffffffffffffffffffffbfefffffff9a0ffffffffffffffffffffffffff7bdeffffff7980ffffffffffffffffffffffffeffffeffffeffd60fffffffffffffffffffffffdefffdefffdeffd40fffffffffffffffffff7ffbfeffbfeffbfeff920fffffffff7fffffffde7f7bdef7bd6f7bdef7900fffffffffffffffffffefffffffffffffffffee0ffffffffffffffffffdefffffffffffffffffec0fffffffffffffffffbfefffffffffffffffffaa0ffffffffffffffff7bdeffffffffffffffff7a80ffffffffffffffeffffeffffffffffffffeffe60fffffffffffffdefffdefffffffffffffdeffe40ffffffffffffbfeffbfeffffffffefffbfeffa20ffffffffeff7bdef7bcefffffffee7f7bdef7a00fffffffffefffffffffefffffffffefffffffce0ffffffffdeffffffffdeffffffffdefffffffcc0fffffffbfefffffffbfefffffffbfefffffff8a0ffffff7bdeffffff7bdeffffff7bdefffffe7080ffffeffffeffffeffffeffffeffffeffffcdec60fffdefffdefffdefffdefffdefffdefffdcdec40ffbbcdeb38bdab49ca307b9ac5a928398a4188200000000000000000000000000000000000000000

set_option maxHeartbeats 4000000 in
def rules : Rules where
  row := row
  packed := packed
  correct := by decide +kernel
  rotate := by decide +kernel

abbrev Table := Network.Table rules

def Legal (h a b : Label) : Prop := (row h a).testBit b.val = true

instance (h a b : Label) : Decidable (Legal h a b) := inferInstanceAs (Decidable (_ = true))

namespace Table
variable {X : Type} (M : Table X)

theorem mirror : ∀ h a b : Label, Legal (converse h) (converse a) (converse b) ↔ Legal h a b :=
  by decide +kernel

def dual : Table X where
  L x y := M.L y x
  turn x y := M.turn y x
  triangle x y z := by
    rw [M.turn x y, M.turn x z, M.turn y z]
    exact (mirror _ _ _).mpr (M.triangle x y z)
  witness x y a b h := by
    have k : Legal (M.L x y) (converse a) (converse b) := by
      rw [M.turn y x]
      exact (mirror _ _ _).mpr h
    obtain ⟨z,p,q⟩ := M.witness _ _ _ _ k
    have inv : ∀ i, converse (converse i) = i := by decide +kernel
    exact ⟨z, by rw [M.turn x z,p,inv], by rw [M.turn y z,q,inv]⟩

def Excluded (k : Nat) := ∀ x y z w : X, M.Has x y 8 → M.Has x z 2 → M.Has y z 2 →
  M.Has x w 2 → M.Has y w 2 → M.Has z w k → False

end Table
end RACatalog.S2N1.RA1300
