/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2955.Base
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part6

/-!
# The refutation of $2955_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o341000030410000440100001110, 0, 1, 3, 4, [0o00200032410, 0o10300004132, 0o10300004123],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0)])
    (imports :=
      [(5, 0o314100030141000110430004440100011310), (5, 0o311100030431000140440001340300011430)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
