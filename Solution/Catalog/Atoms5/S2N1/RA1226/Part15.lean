/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1226.Base
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part14

/-!
# The refutation of $1226_{1316}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1226

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨4, 0o411000030110000110100001110, 0, 1, 1, 4, [0o00100032041, 0o10100032041, 0o20400043210],
    [0, 1, 2]⟩,
   ⟨4, 0o341000040110000310100001110, 0, 1, 2, 4, [0o30400042031, 0o40400042031, 0o50400042031],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o411100030111000110110001110400011130), (5, 0o411100030141000110110001310400011130),
       (5, 0o334100040411000430110003110100011110), (5, 0o223400020141000210110004310400031130),
       (5, 0o324400040141000210110003310400031130), (5, 0o323400040141000210110004310400031130)])
    (CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1226
