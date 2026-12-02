/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part50
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part63
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part65
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part66
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part67

/-!
# The refutation of $2820_{3013}$, part 68
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 68. -/
def lemmas68 : List CycleCode.ChunkLemma :=
  [⟨6, 0o113130010224300120134003210430014340100334310, 0, 1, 3, 3, [0o01200032604,
    0o10200001635, 0o20300006204, 0o11300006523, 0o10200005623, 0o20300006402, 0o20000005406,
    0o30100051362], [0, 0, 1, 2, 2, 3, 4, 3, 4, 5, 5, 1, 6, 7]⟩,
   ⟨6, 0o113130010424300140134003210430014340100334310, 0, 1, 3, 3, [0o30100010563,
    0o40100041365, 0o11300006523, 0o10200005623, 0o20300006402], [0, 1, 2, 3, 2, 3, 4, 4]⟩,
   ⟨6, 0o311310030123400110442001240340033430100142410, 0, 1, 3, 3, [0o11300006543,
    0o10200005643, 0o41100023065, 0o51100030265, 0o20300006214, 0o20300006412, 0o60300006231,
    0o20000005216], [0, 1, 2, 3, 4, 4, 0, 1, 5, 5, 5, 6, 7, 6]⟩,
   ⟨6, 0o133420010131300310124003310430041240100234310, 0, 1, 3, 3, [0o11200003614,
    0o71200003651, 0o100000005236, 0o110300036152, 0o71200005630, 0o120300036150, 0o130200013605,
    0o11300006423, 0o71300006512, 0o10200004623, 0o140200015602], [0, 1, 2, 3, 1, 2, 3, 1, 4, 5,
    6, 4, 5, 6, 4, 5, 7, 8, 7, 9, 8, 9, 8, 1, 10, 8, 1, 10, 8, 1, 4, 5, 10, 4, 5, 10, 4, 5]⟩,
   ⟨6, 0o412310040111300110444002140340031430200134420, 0, 1, 3, 3, [0o150100354160,
    0o20300006215, 0o70300006130, 0o50100012364, 0o40100031264, 0o10200001624, 0o20300006512,
    0o60300006231], [0, 1, 2, 2, 2, 2, 3, 4, 5, 5, 5, 6, 7, 6, 7]⟩]

/-- The networks of the lemmas of part 68 are well formed and occur in no representation. -/
theorem dead68 : ∀ p ∈ lemmas68.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas50.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code)),
       lemmas65.map (fun l => (l.n, l.code)),
       lemmas66.map (fun l => (l.n, l.code)),
       lemmas67.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (4, 1), (4, 2), (3, 2), (3, 6), (3, 7), (4, 0), (1, 0), (3, 8), (2, 10), (3, 11),
       (3, 10), (3, 9), (2, 20)])
    (imports :=
      [(5, 0o134300010123000310210004220200033120), (4, 0o331000030210000320100001110),
       (4, 0o132000010320000330300002230), (5, 0o113300010334000130210003320200034120),
       (5, 0o441100040331000430210001320300011130), (5, 0o343100030421000440110003210200011120),
       (4, 0o243000020430000440400003340), (4, 0o323000030420000240400003240),
       (5, 0o234300020331000330110004310200031120),
       (6, 0o431230040223100320321001230440023240300311430),
       (5, 0o423400040343000230410003440200043120), (5, 0o231400020443000340310001430200043120),
       (5, 0o431400040123000310320001230300043230),
       (6, 0o114140010433100140123004310320013230300413230)])
    (CycleCode.dead_cons dead50 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead65 <|
      CycleCode.dead_cons dead66 <|
      CycleCode.dead_cons dead67 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
