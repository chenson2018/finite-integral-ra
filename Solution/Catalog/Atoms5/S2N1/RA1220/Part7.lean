/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1220.Base
public import Solution.Catalog.Atoms5.S2N1.RA1220.Part6

/-!
# The refutation of $1220_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1220

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o411000030110000110100001110, 0, 1, 1, 4, [0o00100032041, 0o10400043210, 0o20400043210],
    [0, 1, 2]⟩,
   ⟨4, 0o431000030110000410100001110, 0, 1, 1, 4, [0o10300034120, 0o20300034120, 0o30300034210],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o411100030111000110110001110400011130), (5, 0o134100010411000430110003110100011110),
       (5, 0o334100040411000430110003110100011110), (5, 0o143100010341000340110004310100011110)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1220
