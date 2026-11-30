/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 116 of 3013 of type ⟨1, 4, 0⟩

Algebra $116_{3013}$ in the numbering of Maddux: number 116 among the algebras with 4 symmetric
diversity atoms and 0 pairs of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{3013}$ to $3013_{3013}$ in Chapter 8 of Maddux's *Relation Algebras*, where it is given
with diversity cycles `aaa ddd abb caa add bcc bdd cdd abc`.
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $116_{3013}$. -/
abbrev ra116 : AtomStructure (IntegralAtom (Fin 4) (Fin 0)) :=
  integral_cycles% (symm := [a, b, c, d])
    (a, a, a) (d, d, d) (a, b, b) (c, a, a) (a, d, d) (b, c, c) (b, d, d) (c, d, d) (a, b, c)

instance : LawfulAtomStructure ra116 := by integral_cycles_lawful

end RACatalog.S4N0
