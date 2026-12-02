/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0016
public import Cslib.Foundations.RelationAlgebra.Representation

public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra

theorem not_representable_ra16 : ¬Representable (ComplexAlgebra ra16) := by
  sorry

end RACatalog.S1N1
