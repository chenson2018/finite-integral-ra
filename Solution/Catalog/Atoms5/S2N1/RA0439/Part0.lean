/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0439.Base

/-!
# The refutation of $439_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA439

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o112230010214300120143002110420023330300444240, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o112430010214300120143002110430033330300444440, 0, 1, 1, 1, [], []⟩,
   ⟨6, 0o112230010212300120241002120410022330100441110, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o212140020211400120132002110320011440400332230, 0, 1, 2, 1, [], []⟩,
   ⟨6, 0o112130010214100120241002120130013310200411420, 0, 1, 1, 1, [], []⟩,
   ⟨6, 0o112130010214100120241002120130013310300411440, 0, 1, 1, 1, [], []⟩]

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

end RACatalog.S2N1.RA439
