/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0079
public import Solution.Theory.Distinct
public import Solution.Theory.RA79.Nonrepresentable

/-!
# The integral relation algebra $79_{83}$ is not representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra79`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra79 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra79)⟩⟧ 0x16ffbd0fbbde47bdac93decf05041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $79_{83}$ has no representation on any base. -/
theorem not_representable_ra79 : ¬Representable (ComplexAlgebra ra79) :=
  RA79.not_representable

end RACatalog.S0N2
