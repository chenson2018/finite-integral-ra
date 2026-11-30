/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 239 of 3013 of type ⟨1, 4, 0⟩

Algebra $239_{3013}$ in the numbering of Maddux: number 239 among the algebras with 4 symmetric
diversity atoms and 0 pairs of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{3013}$ to $3013_{3013}$ in Chapter 8 of Maddux's *Relation Algebras*, where it is given
with diversity cycles `abb baa acc caa daa bcc cbb dbb dcc abc`.
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $239_{3013}$. -/
abbrev ra239 : AtomStructure (IntegralAtom (Fin 4) (Fin 0)) :=
  integral_cycles% (symm := [a, b, c, d])
    (a, b, b) (b, a, a) (a, c, c) (c, a, a) (d, a, a) (b, c, c) (c, b, b) (d, b, b) (d, c, c)
    (a, b, c)

instance : LawfulAtomStructure ra239 := by integral_cycles_lawful

end RACatalog.S4N0
