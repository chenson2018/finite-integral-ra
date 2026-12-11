/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2508
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2510
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2514

/-!
# The refutation of $1891_{3013}$, part 2515
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2515. -/
def lemmas2515 : List CycleCode.ChunkLemma :=
  [⟨6, 0o343140030341400430313003430410011140300443130, 0, 1, 2, 1, [0o00003450216,
    0o11000235416, 0o20102540361], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2515 are well formed and occur in no representation. -/
theorem dead2515 : ∀ p ∈ lemmas2515.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2508.map (fun l => (l.n, l.code)),
       lemmas2510.map (fun l => (l.n, l.code)),
       lemmas2514.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 15), (2, 0), (1, 3)])
    (imports :=
      [(7, 0o343312030344120430431203440132034310410111340102222110),
       (7, 0o143342010443310440341403430413033440130431110102143310),
       (7, 0o341324030344210430432101440323034330210222220104113110)])
    (CycleCode.dead_cons dead2508 <|
      CycleCode.dead_cons dead2510 <|
      CycleCode.dead_cons dead2514 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
