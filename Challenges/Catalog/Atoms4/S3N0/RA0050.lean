/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0050
public import Cslib.Foundations.RelationAlgebra.Representation

public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra

theorem not_representable_ra50 : ¬Representable (ComplexAlgebra ra50) := by
  sorry

end RACatalog.S3N0
