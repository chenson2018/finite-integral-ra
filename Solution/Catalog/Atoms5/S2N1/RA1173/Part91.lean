/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part90

/-!
# The refutation of $1173_{1316}$, part 91
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 91. -/
def lemmas91 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 1, 2, [0o00200000210], [0]⟩]

/-- The networks of the lemmas of part 91 are well formed and occur in no representation. -/
theorem dead91 : ∀ p ∈ lemmas91.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas90.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o210000020100000110)])
    (CycleCode.dead_cons dead90 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
