/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1054.Base

/-!
# The refutation of $1054_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1054

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o143430010223100320243004220430034330200414420, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o143430010224100320243004220430033330200414420, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o143430010223300320243004220430034330200444420, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o244230020442300330242003320420022330400442230, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o133340010224100420234004220340043440200313320, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o133340010223100420234004220340044440200313320, 0, 1, 4, 4, [], []⟩]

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

end RACatalog.S2N1.RA1054
