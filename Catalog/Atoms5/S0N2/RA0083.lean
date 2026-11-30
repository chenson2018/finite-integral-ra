/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra 83 of 83 of type ⟨1, 0, 2⟩

Algebra $83_{83}$ in the numbering of Maddux: number 83 among the algebras with 0 symmetric
diversity atoms and 2 pairs of nonsymmetric atoms, in the order of the table of the cycles of the
algebras $1_{83}$ to $83_{83}$ in Maddux's *Finite integral relation algebras* (2006), which
consists of excerpts of his book *Relation Algebras*, where it is given with diversity cycles `rrr
sss rrr~ sss~ rrs rrs~ ssr ssr~ srr rsr rss srs`.
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra $83_{83}$. -/
abbrev ra83 : AtomStructure (IntegralAtom (Fin 0) (Fin 2)) :=
  integral_cycles% (nsymm := [r, s])
    (r, r, r) (s, s, s) (r, r, r~) (s, s, s~) (r, r, s) (r, r, s~) (s, s, r) (s, s, r~) (s, r, r)
    (r, s, r) (r, s, s) (s, r, s)

instance : LawfulAtomStructure ra83 := by integral_cycles_lawful

end RACatalog.S0N2
