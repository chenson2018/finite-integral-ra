/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base

/-!
# The refutation of $1267_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o422310030222300220223002220310042240200144120, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o222310020222300220231002220230042420200141420, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o211230020112300110232001120320022440200442220, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o422310030222300220231002220230042420400141430, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o223140020223200220213004220320014140200324220, 0, 1, 2, 2, [], []⟩]

/-- The networks of the lemmas of part 0 are well formed and occur in no representation. -/
theorem dead0 : ∀ p ∈ lemmas0.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
