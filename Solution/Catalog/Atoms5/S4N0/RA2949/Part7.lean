/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2949.Base
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part6

/-!
# The refutation of $2949_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2949

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o413200040341000130420003440100021210, 0, 1, 4, 4, [0o00500521430], [0]⟩,
   ⟨5, 0o413200040341000130240003420100021410, 0, 1, 4, 4, [0o10500521403], [0]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 11), (0, 15)])
    (imports :=
      [(6, 0o142140010413200440341002130420013440100421210),
       (6, 0o142410010214300420314002130240044120100134410)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2949
