/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base

/-!
# The refutation of $1850_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o112320010313200130412002140310033130100222110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o413320040213200120413003140210033120100223110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o342340030312100430432002140320032330300412230, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o413320040313200130321003130210033220300221130, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o433310040431200340321003330210031220100121110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o213210020312100130432003140320022330300112230, 0, 1, 4, 4, [], []⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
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

end RACatalog.S4N0.RA1850
