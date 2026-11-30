/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0722.Base
public import Solution.Catalog.Atoms5.S2N1.RA0722.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0722.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0722.Part3

/-!
# The refutation of $722_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA722

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o113100010114000110310004140200013120, 0, 1, 2, 1, [0o00500540213], [0]⟩,
   ⟨5, 0o114100010411000130210003120400011130, 0, 1, 2, 3, [0o10500503214, 0o20000043215,
    0o30100321054], [0, 1, 2]⟩,
   ⟨5, 0o412100030134000110210002420300013140, 0, 1, 2, 4, [0o40200401532, 0o50100214053,
    0o60100004251], [0, 1, 2, 2]⟩,
   ⟨5, 0o313400040131000110210004420300031140, 0, 1, 4, 1, [0o70300015042, 0o100200004513,
    0o110000003415], [0, 1, 2]⟩,
   ⟨5, 0o413100030234000120110004410300013140, 0, 1, 4, 1, [0o100200003514, 0o120100210453,
    0o110000004315], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (2, 3), (2, 2), (2, 4), (2, 5), (1, 0), (0, 8), (0, 9), (0, 7), (2, 6)])
    (imports :=
      [(6, 0o222130020113100210123002110310014240100414110),
       (6, 0o222340020113100210411002130210044120300311140),
       (6, 0o111320010114400110412001130220043120400232230),
       (6, 0o411310030214100120443001130210043320400114130),
       (6, 0o123410010423100230342004240320034340100112210),
       (6, 0o211310020233400120124001410230044220100133410), (4, 0o132000010320000440400002230),
       (5, 0o134200010314000440310003140100023110), (5, 0o344100040433000330110003410400014130),
       (5, 0o134400010432000430310003440100032110),
       (6, 0o111320010341400140143001310140041310100234310)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA722
