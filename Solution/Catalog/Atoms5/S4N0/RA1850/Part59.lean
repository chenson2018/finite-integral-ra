/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part58

/-!
# The refutation of $1850_{3013}$, part 59
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 59. -/
def lemmas59 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 2, [0o00100002031, 0o10100002031, 0o20200002310], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 59 are well formed and occur in no representation. -/
theorem dead59 : ∀ p ∈ lemmas59.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas58.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o111000010110000110200001120), (4, 0o121000010110000210200001120),
       (4, 0o311000030210000120100001110)])
    (CycleCode.dead_cons dead58 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
