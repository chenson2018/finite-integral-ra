/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0374.Base
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part1

/-!
# The refutation of $374_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA374

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o211000020410000130400001130, 0, 1, 4, 2, [], []⟩,
   ⟨4, 0o211000020110000110200001120, 0, 1, 2, 3, [0o00300034012], [0]⟩,
   ⟨4, 0o241000020410000330400001130, 0, 1, 4, 2, [], []⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(5, 0o111200010231000120210001420100021110)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA374
