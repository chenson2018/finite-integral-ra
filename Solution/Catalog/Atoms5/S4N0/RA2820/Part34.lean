/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part30
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part32
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part33

/-!
# The refutation of $2820_{3013}$, part 34
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 34. -/
def lemmas34 : List CycleCode.ChunkLemma :=
  [⟨6, 0o411230040224200120342001230410024440300322130, 0, 1, 4, 4, [0o00300036412,
    0o10500601254, 0o21000034216, 0o31303246015], [0, 0, 1, 2, 2, 3]⟩,
   ⟨6, 0o232410020324100330444002240440044440300114430, 0, 1, 2, 4, [0o41100051462,
    0o51400061354, 0o40400061354, 0o60300006321], [0, 1, 2, 3]⟩,
   ⟨6, 0o443210040244300420441003440410024440200131120, 0, 1, 4, 4, [0o70102354061,
    0o101500653140], [0, 1]⟩,
   ⟨6, 0o134430010122400310143004210240042420400343440, 0, 1, 4, 4, [0o110104513260,
    0o121300026504, 0o131202530614, 0o130205241603, 0o120300056213, 0o140300056021], [0, 1, 2, 3,
    1, 4, 5, 4]⟩,
   ⟨6, 0o431340040431200340424001340120031210400424240, 0, 1, 4, 4, [0o150200320654,
    0o160402465013, 0o51400060531], [0, 1, 2]⟩,
   ⟨6, 0o313320030111200110442003140210031420400222140, 0, 1, 4, 4, [0o170400163504,
    0o201300536140, 0o210400561340], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 34 are well formed and occur in no representation. -/
theorem dead34 : ∀ p ∈ lemmas34.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 1), (7, 2), (9, 0), (13, 1), (12, 0), (1, 0), (4, 0), (13, 2), (3, 3), (10, 4), (2, 0),
       (13, 4), (5, 0), (3, 4), (13, 6), (0, 12), (6, 11), (11, 5)])
    (imports :=
      [(5, 0o324300030342000230420004440400032240),
       (6, 0o442130040313200430424002140120013210400324240),
       (5, 0o324200030342000230420004440400022240),
       (7, 0o232341020321410330434402240444031340220444420301144230),
       (5, 0o433300040444000340330003430200034320), (5, 0o444400040444000440220004420300044230),
       (4, 0o444000040440000440400004440),
       (7, 0o434134040421240340411204240324011130420321240404424240),
       (6, 0o234340020434100340431004340430034340200411320),
       (7, 0o121234010434230240424401340123024210340324230404343440),
       (5, 0o244300020442000440210004420400032140),
       (7, 0o414233040223410120234104220444023340440344440303114430),
       (5, 0o434400040444000340440004440200044420),
       (6, 0o443340040211300420442003140210031420400432140),
       (7, 0o331214030342140330244401420433022440440114340204443420),
       (6, 0o443410040314300430121003110230044220200131320),
       (6, 0o112230010441300140414002440140021110300334430),
       (6, 0o131320010443400340414001440120033110200244220)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
