/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part21

/-!
# The refutation of $399_{1316}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 2, 2, [0o00200002310, 0o10100002031], [0, 1]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o121000010220000220100001210), (4, 0o132000010210000420200002120)])
    (CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
