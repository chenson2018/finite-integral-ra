/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0439.Base
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part16

/-!
# The refutation of $439_{1316}$, part 17
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA439

open Cslib.RelationAlgebra

/-- The lemmas of part 17. -/
def lemmas17 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010220000120400001230, 0, 1, 2, 3, [0o00100023140, 0o10300034012, 0o20000032014,
    0o30100031240, 0o40300024013], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o241000020410000330100001110, 0, 1, 2, 3, [0o50100013240], [0]⟩]

/-- The networks of the lemmas of part 17 are well formed and occur in no representation. -/
theorem dead17 : ∀ p ∈ lemmas17.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas16.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 3), (0, 0), (0, 2), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o121200010121000210440001230200021320), (5, 0o411100030231000120320001440200011220),
       (5, 0o111100010224000120320001240400013230), (5, 0o112100010244000120420002330200013220),
       (5, 0o422100030233000220310002440100014110), (5, 0o334100040241000420410003330200011120)])
    (CycleCode.dead_cons dead16 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA439
