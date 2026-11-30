/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0434.Base

/-!
# The refutation of $434_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA434

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨7, 0o411424030131310110113401410132031110140244410403132330, 0, 1, 1, 1, [], []⟩,
   ⟨7, 0o144141010121430310232303220241011420130332310301441440, 0, 1, 1, 1, [], []⟩,
   ⟨7, 0o114414010142310110223403320231032220140144410403131330, 0, 1, 1, 1, [], []⟩,
   ⟨7, 0o131313010212430420414101130241042120130133310304411440, 0, 1, 1, 1, [], []⟩]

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

end RACatalog.S2N1.RA434
