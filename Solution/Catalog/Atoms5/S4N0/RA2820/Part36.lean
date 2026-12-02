/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part34
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part35

/-!
# The refutation of $2820_{3013}$, part 36
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 36. -/
def lemmas36 : List CycleCode.ChunkLemma :=
  [⟨6, 0o122240010144200210324002430240024220300424430, 0, 1, 4, 4, [0o01000035206,
    0o10204501623, 0o20400060532], [0, 1, 2]⟩,
   ⟨6, 0o144320010133200410414004340140033110200224420, 0, 1, 4, 4, [0o30100050261,
    0o40500652341, 0o30100050361], [0, 1, 2]⟩,
   ⟨6, 0o431210040213100320244001120440023440200114420, 0, 1, 3, 4, [0o50300526031,
    0o60400061534, 0o70500621043, 0o101500602135, 0o110200032615], [0, 1, 2, 2, 3, 4]⟩,
   ⟨6, 0o443310040214300420443003140310034430200133120, 0, 1, 4, 4, [0o120400562431,
    0o30300056432], [0, 1]⟩,
   ⟨6, 0o211240020142400110342001430420022440300442230, 0, 1, 4, 4, [0o130200423615,
    0o120000253416, 0o140500630542], [0, 1, 2]⟩,
   ⟨6, 0o142240010314200430442002140210024420300422130, 0, 1, 4, 4, [0o120500624513,
    0o150300526134], [0, 1]⟩,
   ⟨6, 0o431230040423100340443001240310023430400313140, 0, 1, 4, 4, [0o150200421630], [0, 0]⟩,
   ⟨6, 0o124240010123200210421004240420023240300421230, 0, 1, 4, 4, [0o160205430621,
    0o170304306512, 0o200303406521], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 36 are well formed and occur in no representation. -/
theorem dead36 : ∀ p ∈ lemmas36.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 0), (11, 0), (0, 0), (1, 0), (11, 1), (7, 9), (4, 0), (5, 17), (2, 3), (10, 2),
       (10, 3), (9, 0), (2, 4), (10, 1), (11, 6), (3, 67), (6, 25)])
    (imports :=
      [(5, 0o324200030342000230420004440400022240),
       (7, 0o124341010423220240344404230422033440440424240301242430),
       (5, 0o444400040444000440220004420300044230), (5, 0o244300020442000440210004420400032140),
       (7, 0o424422040123440210441304240431043440110241310302431130),
       (6, 0o111320010242400120324001430420032240400244240),
       (5, 0o432100040243000320340002430200013420),
       (6, 0o243220020441200440234003420140021310200224420),
       (6, 0o234340020434100340431004340430034340200411320),
       (6, 0o443210040244300420441003440410024440200131120),
       (6, 0o134430010122400310143004210240042420400343440),
       (6, 0o414220040334100130341004330430024440200211320),
       (6, 0o443340040211300420442003140210031420400432140),
       (6, 0o232410020324100330444002240440044440300114430),
       (7, 0o124342010121230210134204210423031340440424240402323440),
       (7, 0o121132010132240210443201340444012440240323420402424440),
       (7, 0o113242010241230120442303440344021430420422440402334240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
