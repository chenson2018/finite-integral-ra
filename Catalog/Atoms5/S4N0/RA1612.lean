/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 1612 of 3013 of type ⟨1, 4, 0⟩

Algebra $1612_{3013}$ in the numbering of Maddux: number 1612 among the algebras with 4 symmetric
diversity atoms and 0 pairs of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{3013}$ to $3013_{3013}$ in Chapter 8 of Maddux's *Relation Algebras*, where it is given
with diversity cycles `aaa bbb ccc ddd abb baa acc add daa bcc cbb bdd dbb cdd abc abd acd`.
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $1612_{3013}$. -/
abbrev ra1612 : AtomStructure (IntegralAtom (Fin 4) (Fin 0)) :=
  integral_cycles% (symm := [a, b, c, d])
    (a, a, a) (b, b, b) (c, c, c) (d, d, d) (a, b, b) (b, a, a) (a, c, c) (a, d, d) (d, a, a)
    (b, c, c) (c, b, b) (b, d, d) (d, b, b) (c, d, d) (a, b, c) (a, b, d) (a, c, d)

instance : LawfulAtomStructure ra1612 := by integral_cycles_lawful

end RACatalog.S4N0
