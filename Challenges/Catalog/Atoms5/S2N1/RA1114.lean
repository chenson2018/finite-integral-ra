/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1114
public import Cslib.Foundations.RelationAlgebra.Representation

public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra

theorem not_representable_ra1114 : ¬Representable (ComplexAlgebra ra1114) := by
  sorry

end RACatalog.S2N1
