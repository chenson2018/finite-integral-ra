/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part3

/-!
# The refutation of $2690_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o341000030410000440300001130, 0, 1, 2, 4, [0o00100031240, 0o10400043210], [0, 1]⟩,
   ⟨4, 0o344000030440000440300004430, 0, 1, 2, 4, [0o20000032014, 0o30200032410], [0, 1]⟩,
   ⟨4, 0o141000010310000430300001130, 0, 1, 4, 4, [0o40100031042, 0o50100031042, 0o60100001342],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 12), (0, 13), (0, 15), (0, 16), (0, 17)])
    (imports :=
      [(5, 0o433100040443000340310003430200013120), (5, 0o444200040341000430410004440300021130),
       (5, 0o344300030443000440320004430400033240), (5, 0o344400030444000440420004440300044230),
       (5, 0o412100040343000130410002440100013110), (5, 0o413100040343000130410003440100013110),
       (5, 0o314100030443000140310004430200013120)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
