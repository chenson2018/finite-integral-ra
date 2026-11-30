/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 1284 of 1316 of type ⟨1, 2, 1⟩

Algebra $1284_{1316}$ in the numbering of Maddux: number 1284 among the algebras with 2 symmetric
diversity atoms and 1 pair of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{1316}$ to $1316_{1316}$ in Chapter 8 of Maddux's *Relation Algebras*, where it is given
with diversity cycles `aaa bbb rrr rrr~ abb baa arr rar brr raa rbb rra rrb abr bar`.
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $1284_{1316}$. -/
abbrev ra1284 : AtomStructure (IntegralAtom (Fin 2) (Fin 1)) :=
  integral_cycles% (symm := [a, b]) (nsymm := r)
    (a, a, a) (b, b, b) (r, r, r) (r, r, r~) (a, b, b) (b, a, a) (a, r, r) (r, a, r) (b, r, r)
    (r, a, a) (r, b, b) (r, r, a) (r, r, b) (a, b, r) (b, a, r)

instance : LawfulAtomStructure ra1284 := by integral_cycles_lawful

end RACatalog.S2N1
