/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1883.Base

/-!
# The refutation of $1883_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1883

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o222430020434300240441002340410044440300331130, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o244430020224300420343004230410044440300333130, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o421220040424400240433001240440024340400243440, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o441420040333100430244001320210043420200214120, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o442440040312200430133002110420042340400423240, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o342440030424400440444002240440044440300444430, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o434430040424300340134004210430044340400334340, 0, 1, 3, 3, [], []⟩]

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

end RACatalog.S4N0.RA1883
