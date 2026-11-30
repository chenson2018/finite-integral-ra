/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 7 of 7 of type ⟨1, 2, 0⟩

Algebra $7_{7}$ in the numbering of Maddux: number 7 among the algebras with 2 symmetric diversity
atoms and 0 pairs of nonsymmetric atoms, in the order of the table of the cycles of the algebras
$1_{7}$ to $7_{7}$ in Maddux's *Finite integral relation algebras* (2006), which consists of
excerpts of his book *Relation Algebras*, where it is given with diversity cycles `aaa bbb abb baa`.
-/

@[expose] public section

namespace RACatalog.S2N0

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $7_{7}$. -/
abbrev ra7 : AtomStructure (IntegralAtom (Fin 2) (Fin 0)) :=
  integral_cycles% (symm := [a, b]) (a, a, a) (b, b, b) (a, b, b) (b, a, a)

instance : LawfulAtomStructure ra7 := by integral_cycles_lawful

end RACatalog.S2N0
