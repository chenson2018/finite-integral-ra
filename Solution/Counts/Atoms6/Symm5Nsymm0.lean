/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralAtomStructure
import Solution.Counts.Atoms6.S5N0.Group

public section

namespace Cslib.RelationAlgebra.IntegralAtom.IsoClass

theorem card_ofSymmNsymm_five_zero : Nat.card (ofSymmNsymm 5 0) = 3849920 :=
  RACert.S5N0.count

end Cslib.RelationAlgebra.IntegralAtom.IsoClass
