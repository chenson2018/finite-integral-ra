/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.RA1042.Check
public import Solution.Theory.RA1042.Layers
public import Solution.Theory.RA1042.Lift
public import Solution.Theory.RA1042.Limit

@[expose] public section

namespace RACatalog.S2N1.RA1042

open Cslib.RelationAlgebra

theorem Table.representable (A : Table) (h : A.Header) (rows : A.Covered 0 A.n) :
    Representable (ComplexAlgebra ra1042) :=
  representable_of_canExtend (canExtend (mixed_of_nonempty
    (mixed_of_valid A.diagram (A.valid h rows)))) start

end RACatalog.S2N1.RA1042
