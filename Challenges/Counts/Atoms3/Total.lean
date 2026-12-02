/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Challenges.Counts.Atoms3.Symm0Nsymm1
public import Challenges.Counts.Atoms3.Symm2Nsymm0

public section

namespace Cslib.RelationAlgebra.IntegralAtom.IsoClass

theorem card_ofAtoms_three : Nat.card (ofAtoms 3) = 10 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(card_ofSymmNsymm_two_zero) + $(card_ofSymmNsymm_zero_one))

end Cslib.RelationAlgebra.IntegralAtom.IsoClass
