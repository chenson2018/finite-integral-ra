/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 2 of 2 of type ⟨1, 1, 0⟩

Algebra $2_{2}$ in the numbering of Maddux: number 2 among the algebras with 1 symmetric diversity
atom and 0 pairs of nonsymmetric atoms, in the order of the table of the cycles of the algebras
$1_{2}$ to $2_{2}$ in Maddux's *Finite integral relation algebras* (2006), which consists of
excerpts of his book *Relation Algebras*, where it is given with diversity cycles `aaa`.
-/

@[expose] public section

namespace RACatalog.S1N0

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $2_{2}$. -/
abbrev ra2 : AtomStructure (IntegralAtom (Fin 1) (Fin 0)) :=
  integral_cycles% (symm := a) (a, a, a)

instance : LawfulAtomStructure ra2 := by integral_cycles_lawful

end RACatalog.S1N0
