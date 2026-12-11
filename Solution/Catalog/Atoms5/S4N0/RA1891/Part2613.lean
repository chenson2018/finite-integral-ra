/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part594
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part654
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2210
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2332
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2377
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2391
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2396
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2444
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2558
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2582
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2586
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2597
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2605
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2612
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2613
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2613. -/
def lemmas2613 : List CycleCode.ChunkLemma :=
  [⟨8, 0o414424340411233140231344120313441330423221140214333220133443110, 0, 1, 4, 4,
    [0x01400085701, 0x10200653807, 0x21200036875, 0x30230746812, 0x40300078563, 0x50553810764,
    0x61780517263, 0x01400087510, 0x70400084710, 0x11200604871, 0x20200746810, 0x81537806412,
    0x90401582763], [0, 1, 0, 2, 0, 3, 4, 5, 0, 6, 7, 7, 8, 1, 8, 9, 7, 7, 0, 1, 0, 2, 7, 7, 8,
    10, 8, 9, 7, 7, 7, 0, 11, 4, 5, 0, 12, 8, 0]⟩,
   ⟨8, 0o313224430143333110434143440314323330444234140224314420143434210, 0, 1, 4, 3,
    [0x10300318640, 0x71100056183, 0x20400486310, 0x11000531048, 0x20400486710, 0xa0780143267,
    0x01200034810], [0, 1, 2, 2, 3, 3, 4, 5, 6, 6, 2, 2]⟩,
   ⟨8, 0o433431440413343340214333120312343130132334110341432330143332410, 0, 1, 4, 4,
    [0x40400082610, 0x70100017086, 0xb0021067458, 0x41200023871, 0x70400087653, 0x11200137865,
    0xc0345328610, 0xd0786175032], [0, 1, 2, 3, 4, 1, 5, 3, 6, 7, 4]⟩,
   ⟨8, 0o332113430411224340331432130413211340344121130313243430144324110, 0, 1, 3, 3,
    [0xe0200051873, 0xf0101547283, 0x71400085710, 0x71100037685, 0x10200317850, 0x100527815063,
    0x111200735801], [0, 1, 0, 2, 3, 4, 5, 2, 6]⟩,
   ⟨5, 0o143400010344000430430003440100044310, 0, 1, 3, 3, [0xe1000041325, 0x41400052410,
    0x110400254301, 0x121300435201, 0x20300245310, 0x11500504321], [0, 1, 2, 1, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 2613 are well formed and occur in no representation. -/
theorem dead2613 : ∀ p ∈ lemmas2613.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas594.map (fun l => (l.n, l.code)),
       lemmas654.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2210.map (fun l => (l.n, l.code)),
       lemmas2332.map (fun l => (l.n, l.code)),
       lemmas2377.map (fun l => (l.n, l.code)),
       lemmas2391.map (fun l => (l.n, l.code)),
       lemmas2396.map (fun l => (l.n, l.code)),
       lemmas2444.map (fun l => (l.n, l.code)),
       lemmas2458.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2558.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2582.map (fun l => (l.n, l.code)),
       lemmas2586.map (fun l => (l.n, l.code)),
       lemmas2597.map (fun l => (l.n, l.code)),
       lemmas2605.map (fun l => (l.n, l.code)),
       lemmas2612.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 6), (17, 1), (16, 0), (6, 10), (10, 0), (8, 24), (8, 25), (2, 5), (7, 28), (9, 20),
       (3, 10), (5, 23), (0, 8), (1, 3), (13, 10), (4, 14), (11, 22), (14, 0), (15, 0)])
    (imports :=
      [(5, 0o413300040134000110430003340100034310),
       (6, 0o413340040334100130134003310430034340300414330),
       (6, 0o443430040113400410333003130440043340100343410),
       (8, 0o343142430343411430443423440133113410132443310412143340241212120),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o333414230423413340443333240143343410334143430444133340123334410),
       (8, 0o343413330314144430411343140324244130233111220233434320134423310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o334142330443332340314324430431113140142434310412331440232212120),
       (8, 0o144133310342432430311434430234412120224341320443344240132344410),
       (8, 0o434311340134234310442344340314334430432122140321334330334432230),
       (8, 0o343314130141234410343343430414331440331123130244334320114431410),
       (8, 0o231412320144433310113321410333444130144143310432333440133244310),
       (8, 0o141144310444333440131331410344314330314431430244334120133334410),
       (6, 0o313440030413300140334003130410043340100434110),
       (8, 0o132413410433334340331432330211443320141131110233341420144341310),
       (8, 0o123112310433431240343333330412413440343143130442332440131343410),
       (6, 0o143340010433300440143003310440033440100433410),
       (6, 0o133340010343300330144003410430033440100434310)])
    (CycleCode.dead_cons dead594 <|
      CycleCode.dead_cons dead654 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2210 <|
      CycleCode.dead_cons dead2332 <|
      CycleCode.dead_cons dead2377 <|
      CycleCode.dead_cons dead2391 <|
      CycleCode.dead_cons dead2396 <|
      CycleCode.dead_cons dead2444 <|
      CycleCode.dead_cons dead2458 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2558 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2582 <|
      CycleCode.dead_cons dead2586 <|
      CycleCode.dead_cons dead2597 <|
      CycleCode.dead_cons dead2605 <|
      CycleCode.dead_cons dead2612 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
