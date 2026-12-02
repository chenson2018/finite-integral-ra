/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0913
public import Cslib.Foundations.RelationAlgebra.Representation

public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra

theorem not_representable_ra913 : ¬Representable (ComplexAlgebra ra913) := by
  sorry

end RACatalog.S2N1
