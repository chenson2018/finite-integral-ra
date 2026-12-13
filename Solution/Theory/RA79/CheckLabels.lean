/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.Int.Basic

/-!
# The four labels in the finite checks

The order is positive red, negative red, forward blue, reverse blue.
The checker uses signed integers 1, -1, 2, -2 in that order.
All three arguments of `legal` refer to edges xy, yz, xz.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Checks

abbrev Label := Fin 4

def signed (d : Label) : ℤ := match d.val with
  | 0 => 1
  | 1 => -1
  | 2 => 2
  | _ => -2

def rev (d : Label) : Label := match d.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

def legal (a b c : Label) : Bool :=
  if (signed a).natAbs == 1 && (signed b).natAbs == 1 && (signed c).natAbs == 1 then
    signed a == signed b && signed a == -signed c
  else if (signed a).natAbs == 2 && (signed b).natAbs == 2 && (signed c).natAbs == 2 then
    signed a != signed b || signed a == signed c
  else true

end RACatalog.S0N2.RA79.Checks
