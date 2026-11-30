/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part28

/-!
# The refutation of $738_{1316}$, part 29
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 29. -/
def lemmas29 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 1, 2, [0o00100000021], [0]⟩]

/-- The networks of the lemmas of part 29 are well formed and occur in no representation. -/
theorem dead29 : ∀ p ∈ lemmas29.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas28.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o110000010200000120)])
    (CycleCode.dead_cons dead28 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
