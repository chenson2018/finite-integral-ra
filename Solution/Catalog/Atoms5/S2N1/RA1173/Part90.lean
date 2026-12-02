/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part89

/-!
# The refutation of $1173_{1316}$, part 90
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 90. -/
def lemmas90 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 1, 3, [0o00200001320, 0o10100001230], [0, 1]⟩]

/-- The networks of the lemmas of part 90 are well formed and occur in no representation. -/
theorem dead90 : ∀ p ∈ lemmas90.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas89.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o421000030210000220100001110), (4, 0o241000020310000340100001110)])
    (CycleCode.dead_cons dead89 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
