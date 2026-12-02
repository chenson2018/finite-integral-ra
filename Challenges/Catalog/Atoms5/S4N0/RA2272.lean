/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2272
public import Cslib.Foundations.RelationAlgebra.Representation

public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra

theorem not_representable_ra2272 : ¬Representable (ComplexAlgebra ra2272) := by
  sorry

end RACatalog.S4N0
