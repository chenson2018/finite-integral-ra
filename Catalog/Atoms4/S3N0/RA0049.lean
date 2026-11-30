/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 49 of 65 of type ⟨1, 3, 0⟩

Algebra $49_{65}$ in the numbering of Maddux: number 49 among the algebras with 3 symmetric
diversity atoms and 0 pairs of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{65}$ to $65_{65}$ in Maddux's *Finite integral relation algebras* (2006), which
consists of excerpts of his book *Relation Algebras*, where it is given with diversity cycles `bbb
ccc abb baa caa bcc abc`.
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $49_{65}$. -/
abbrev ra49 : AtomStructure (IntegralAtom (Fin 3) (Fin 0)) :=
  integral_cycles% (symm := [a, b, c])
    (b, b, b) (c, c, c) (a, b, b) (b, a, a) (c, a, a) (b, c, c) (a, b, c)

instance : LawfulAtomStructure ra49 := by integral_cycles_lawful

end RACatalog.S3N0
