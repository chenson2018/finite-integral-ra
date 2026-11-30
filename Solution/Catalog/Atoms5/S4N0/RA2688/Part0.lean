/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2688.Base

/-!
# The refutation of $2688_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2688

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o321110030434400240444001340440014440200144420, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o431210040434200340444001340440024440300124430, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o324110030444400240444004440320014430400144240, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o342120030242100420324002430420012240400214240, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o342320030242100420324002430420032240400214240, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o342420030242100420324002430420042240400214240, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o342210030214200420342002130240024420400122440, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o432420040212300320324002130420042240400234240, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o342420030212400420324002130420042240400244240, 0, 1, 4, 4, [], []⟩]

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

end RACatalog.S4N0.RA2688
