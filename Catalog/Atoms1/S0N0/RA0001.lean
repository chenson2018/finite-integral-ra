/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 1 of 1 of type ⟨1, 0, 0⟩

Algebra $1_{1}$ in the numbering of Maddux: number 1 among the algebras with 0 symmetric diversity
atoms and 0 pairs of nonsymmetric atoms, in the order of the table of the cycles of the algebra
$1_{1}$ in Maddux's *Finite integral relation algebras* (2006), which consists of excerpts of his
book *Relation Algebras*, where it is given with no diversity cycles.
-/

@[expose] public section

namespace RACatalog.S0N0

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $1_{1}$. -/
abbrev ra1 : AtomStructure (IntegralAtom (Fin 0) (Fin 0)) :=
  integral_cycles%

instance : LawfulAtomStructure ra1 := by integral_cycles_lawful

end RACatalog.S0N0
