/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 48 of 3013 of type ⟨1, 4, 0⟩

Algebra $48_{3013}$ in the numbering of Maddux: number 48 among the algebras with 4 symmetric
diversity atoms and 0 pairs of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{3013}$ to $3013_{3013}$ in Chapter 8 of Maddux's *Relation Algebras*, where it is given
with diversity cycles `aaa bbb ccc baa caa add daa bcc bdd cdd`.
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $48_{3013}$. -/
abbrev ra48 : AtomStructure (IntegralAtom (Fin 4) (Fin 0)) :=
  integral_cycles% (symm := [a, b, c, d])
    (a, a, a) (b, b, b) (c, c, c) (b, a, a) (c, a, a) (a, d, d) (d, a, a) (b, c, c) (b, d, d)
    (c, d, d)

instance : LawfulAtomStructure ra48 := by integral_cycles_lawful

end RACatalog.S4N0
