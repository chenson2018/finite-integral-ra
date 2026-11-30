/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1226.Base
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part11

/-!
# The refutation of $1226_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1226

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨4, 0o141000010410000330100001110, 0, 1, 1, 1, [0o00100013240, 0o10100021340, 0o10100031240],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0)])
    (imports :=
      [(5, 0o331100040111000410110001110100011110), (5, 0o411100030311000140310001140100011110)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1226
