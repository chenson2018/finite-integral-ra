/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 123 of 1316 of type ⟨1, 2, 1⟩

Algebra $123_{1316}$ in the numbering of Maddux: number 123 among the algebras with 2 symmetric
diversity atoms and 1 pair of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{1316}$ to $1316_{1316}$ in Chapter 8 of Maddux's *Relation Algebras*, where it is given
with diversity cycles `bbb abb rbb rra`.
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $123_{1316}$. -/
abbrev ra123 : AtomStructure (IntegralAtom (Fin 2) (Fin 1)) :=
  integral_cycles% (symm := [a, b]) (nsymm := r) (b, b, b) (a, b, b) (r, b, b) (r, r, a)

instance : LawfulAtomStructure ra123 := by integral_cycles_lawful

end RACatalog.S2N1
