/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part63
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part66

/-!
# The refutation of $2820_{3013}$, part 67
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 67. -/
def lemmas67 : List CycleCode.ChunkLemma :=
  [⟨4, 0o243000020430000440400003340, 0, 1, 4, 4, [0o00400041032, 0o11400041032], [0, 1]⟩,
   ⟨4, 0o331000030210000320100001110, 0, 1, 1, 4, [0o20100003241, 0o30100003241, 0o40100023140],
    [0, 1, 2]⟩,
   ⟨4, 0o132000010320000330300002230, 0, 1, 4, 4, [0o50100010342, 0o50100010243], [0, 1]⟩]

/-- The networks of the lemmas of part 67 are well formed and occur in no representation. -/
theorem dead67 : ∀ p ∈ lemmas67.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code)),
       lemmas66.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 0), (2, 3), (1, 0), (2, 4), (2, 5)])
    (imports :=
      [(5, 0o442200040444000440330002430200024320), (5, 0o444400040444000440220004420300044230),
       (5, 0o111100010323000130320001230400013240), (4, 0o323000030420000240400003240),
       (5, 0o324100030341000230410004440100011110), (5, 0o334300030242000320410004440100032110)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead66 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
