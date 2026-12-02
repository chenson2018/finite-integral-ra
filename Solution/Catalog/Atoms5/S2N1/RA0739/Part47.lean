/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part46

/-!
# The refutation of $739_{1316}$, part 47
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 47. -/
def lemmas47 : List CycleCode.ChunkLemma :=
  [⟨3, 0o410000030100000110, 0, 1, 3, 4, [0o00100002031, 0o10300003021, 0o20100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 47 are well formed and occur in no representation. -/
theorem dead47 : ∀ p ∈ lemmas47.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas46.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o124000010310000240400003130), (4, 0o444000030110000310400003130),
       (4, 0o441000030310000340400001130)])
    (CycleCode.dead_cons dead46 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
