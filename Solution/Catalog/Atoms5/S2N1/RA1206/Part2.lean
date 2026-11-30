/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1206.Base
public import Solution.Catalog.Atoms5.S2N1.RA1206.Part1

/-!
# The refutation of $1206_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1206

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o413000030110000110400004130, 0, 1, 1, 3, [0o00000023014, 0o10000023014], [0, 1]⟩,
   ⟨4, 0o131000010110000410400001130, 0, 1, 4, 1, [0o20300024310, 0o00300024013, 0o10300024013],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(5, 0o311100040311000140310001140400011130), (5, 0o311100040312000140310001140400012130),
       (5, 0o111100010113000110310001140400014130)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1206
