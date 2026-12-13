/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module
public import Solution.Theory.Network.Table
public import Solution.Theory.Network.Game


@[expose] public section
namespace RACatalog.S2N1.RA760
open Network

def row (i j : Label) : Nat :=
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 4
  | 0, 3 => 8
  | 0, 4 => 16
  | 1, 0 => 2
  | 1, 1 => 27
  | 1, 2 => 28
  | 2, 0 => 4
  | 2, 1 => 28
  | 2, 2 => 31
  | 2, 3 => 14
  | 2, 4 => 22
  | 3, 0 => 16
  | 3, 2 => 22
  | 3, 3 => 31
  | 3, 4 => 26
  | 4, 0 => 8
  | 4, 2 => 14
  | 4, 3 => 26
  | 4, 4 => 31
  | _, _ => 30

def packed : Nat := nat_lit 0xffffffffffffffffffffffffffffffffffffffe0ffffffffffffffffffffffffffffffffffffffc0fffffffffffffffffffffffffffffffffffffba0ffffffffffffffffffffffffffffffffffff7b80ffffffffffffffffffffffffffffffffffefff60fffffffffffffffffffffffffffffffffdefff40ffffffffffffffffffffffffffffffffbfeffb20fffffffffffffffffffffffffffffff7bdef7b00fffffffffffffffffffffffffffffefffffffde0ffffffffffffffffffffffffffffdefffffffdc0fffffffffffffffffffffffffffbfefffffff9a0ffffffffffffffffffffffffff7bdeffffff7980ffffffffffffffffffffffffeffffeffffeffd60fffffffffffffffffffffffdefffdefffdeffd40ffffffffffffffffffffffbfeffb7aff9eeff920fffffffffffffffffffff7bdef7b5af79cef7900fffffffffffffffffffefffffffffffffffffee0ffffffffffffffffffdefffffffffffffffffec0fffffffffffffffffbfefffffffffffffffffaa0ffffffffffffffff7bdeffffffffffffffff7a80ffffffffffffffeffffeffffffffffffffeffe60fffffffffffffdefffdefffffffffffffdeffe40ffffffffffffbfeffb7affffffffffffaf6ffa20fffffffffff7bdef7b5afffffffffff7ad6f7a00fffffffffefffffffffefffffffffefffffffce0ffffffffdeffffffffdeffffffffdefffffffcc0fffffffbfefffffffaf6fffffff9eefffffff8a0ffffff7bdeffffff7ad6ffffff79cefffffe7080ffffeffffeffffeffffeffffeffffeffffcdec60fffdefffdefffdefffdefffdefffdefffdcdec40ffbbcdeb38bdab49ca307b9ac5a928398a4188200000000000000000000000000000000000000000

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

def Excluded := ∀ x y (_ : X), M.Has x y 2 → False

end Table
end RACatalog.S2N1.RA760
