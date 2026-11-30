/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2776.Base
public import Solution.Catalog.Atoms5.S4N0.RA2776.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2776.Part4

/-!
# The refutation of $2776_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2776

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o321000030210000220100001110, 0, 1, 4, 4, [0o00300014320], [0]⟩,
   ⟨4, 0o231000020210000320200001120, 0, 1, 4, 4, [0o10200002413, 0o20100001342, 0o30100032041],
    [0, 1, 2]⟩,
   ⟨4, 0o231000020210000320300001130, 0, 1, 4, 4, [0o40400043012, 0o50400043012, 0o61400040312],
    [0, 1, 2]⟩,
   ⟨4, 0o132000010410000340200002120, 0, 1, 4, 4, [0o70000023014, 0o100400041302, 0o110300004213,
    0o120200021430], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (0, 4), (1, 6), (1, 7), (0, 5), (1, 8)])
    (imports :=
      [(5, 0o422100040444000240310002430100014110), (5, 0o142100010322000430420002240300012230),
       (5, 0o214100020342000130420004440300012230), (5, 0o214300020142000110420004440400032240),
       (5, 0o244300020132000410310004330200032120), (5, 0o444300040132000410310004330200032120),
       (5, 0o444400040232000420310004330100042110), (5, 0o114200010231000120240004320400021440),
       (5, 0o444200040324000430210004220100024110), (5, 0o412200040341000130410002440300021130),
       (5, 0o431100040432000340440001340200012420)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2776
