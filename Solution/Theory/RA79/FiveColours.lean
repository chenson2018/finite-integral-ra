/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Deletion

/-! # Five normalized colours and the triangle rule -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe

def inv5 (x : Fin 5) : Fin 5 :=
  match x with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 3

def tri5 (x y z : Fin 5) : Bool :=
  if x = 0 then y == z
  else if y = 0 then x == z
  else if z = 0 then x == inv5 y
  else if x.val ≤ 2 ∧ y.val ≤ 2 ∧ z.val ≤ 2 then x == y && x == inv5 z
  else !(x == y && x == inv5 z && 3 ≤ x.val)

theorem inv5_inv5 (x : Fin 5) : inv5 (inv5 x) = x := by revert x; decide +kernel

def noRoot5 (a b c d : Fin 5) :=
  Red a.val → Deletion.Blue b.val → Red c.val → Red d.val → False

end RACatalog.S0N2.RA79.PageCover.Probe
