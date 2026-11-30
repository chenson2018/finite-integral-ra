/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 35 of 37 of type ⟨1, 1, 1⟩

Algebra $35_{37}$ in the numbering of Maddux: number 35 among the algebras with 1 symmetric
diversity atom and 1 pair of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{37}$ to $37_{37}$ in Maddux's *Finite integral relation algebras* (2006), which
consists of excerpts of his book *Relation Algebras*, where it is given with diversity cycles `aaa
rrr~ arr rar raa rra`.
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $35_{37}$. -/
abbrev ra35 : AtomStructure (IntegralAtom (Fin 1) (Fin 1)) :=
  integral_cycles% (symm := a) (nsymm := r)
    (a, a, a) (r, r, r~) (a, r, r) (r, a, r) (r, a, a) (r, r, a)

instance : LawfulAtomStructure ra35 := by integral_cycles_lawful

end RACatalog.S1N1
