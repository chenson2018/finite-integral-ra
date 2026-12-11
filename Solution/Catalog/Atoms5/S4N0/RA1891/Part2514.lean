/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2513

/-!
# The refutation of $1891_{3013}$, part 2514
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2514. -/
def lemmas2514 : List CycleCode.ChunkLemma :=
  [⟨7, 0o143342010443310440341403430413033440130431110102143310, 0, 1, 2, 1, [0o00000240317,
    0o11341657023], [0, 0, 0, 1]⟩]

/-- The networks of the lemmas of part 2514 are well formed and occur in no representation. -/
theorem dead2514 : ∀ p ∈ lemmas2514.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1303.map (fun l => (l.n, l.code)),
       lemmas2513.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 15), (1, 1)])
    (imports :=
      [(6, 0o434120040431200340312004330120011110100222210),
       (8, 0o133333410341111330122443410114331210244312120443144440341434430)])
    (CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead2513 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
