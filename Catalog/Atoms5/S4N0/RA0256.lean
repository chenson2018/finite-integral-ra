/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 256 of 3013 of type ⟨1, 4, 0⟩

Algebra $256_{3013}$ in the numbering of Maddux: number 256 among the algebras with 4 symmetric
diversity atoms and 0 pairs of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{3013}$ to $3013_{3013}$ in Chapter 8 of Maddux's *Relation Algebras*, where it is given
with diversity cycles `ddd daa dbb cdd abc abd`.
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $256_{3013}$. -/
abbrev ra256 : AtomStructure (IntegralAtom (Fin 4) (Fin 0)) :=
  integral_cycles% (symm := [a, b, c, d])
    (d, d, d) (d, a, a) (d, b, b) (c, d, d) (a, b, c) (a, b, d)

instance : LawfulAtomStructure ra256 := by integral_cycles_lawful

end RACatalog.S4N0
