/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part551
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1049
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1265
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1938
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1989
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2216
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2245
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2284
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2314
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2363
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2364
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2392
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2394
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2439
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2457
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2538
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2551
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2552
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2552. -/
def lemmas2552 : List CycleCode.ChunkLemma :=
  [⟨8, 0o144133410432341440344114330341312430311334430443411140341131430, 0, 1, 1, 3,
    [0x00306748251, 0x11054136728, 0x21000714628, 0x30315468072, 0x40241056872, 0x20000167428,
    0x50047613528, 0x60264072851, 0x71100037182, 0x81472486351, 0x71300008641, 0x90554801276,
    0xa0447286015, 0xb0070564128, 0xc1300008641, 0xd1782740615, 0xe1112576084, 0xf0542870615,
    0x101157623184, 0x110442387651, 0x120172650184, 0x131021506748, 0x141576810425,
    0x150467381425, 0x161426187405, 0x171060254178, 0x181062074158], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    3, 4, 9, 8, 10, 10, 10, 0, 11, 2, 12, 2, 5, 13, 14, 15, 16, 14, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26]⟩]

/-- The networks of the lemmas of part 2552 are well formed and occur in no representation. -/
theorem dead2552 : ∀ p ∈ lemmas2552.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas551.map (fun l => (l.n, l.code)),
       lemmas1049.map (fun l => (l.n, l.code)),
       lemmas1265.map (fun l => (l.n, l.code)),
       lemmas1517.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1938.map (fun l => (l.n, l.code)),
       lemmas1989.map (fun l => (l.n, l.code)),
       lemmas2199.map (fun l => (l.n, l.code)),
       lemmas2216.map (fun l => (l.n, l.code)),
       lemmas2245.map (fun l => (l.n, l.code)),
       lemmas2284.map (fun l => (l.n, l.code)),
       lemmas2314.map (fun l => (l.n, l.code)),
       lemmas2363.map (fun l => (l.n, l.code)),
       lemmas2364.map (fun l => (l.n, l.code)),
       lemmas2392.map (fun l => (l.n, l.code)),
       lemmas2394.map (fun l => (l.n, l.code)),
       lemmas2439.map (fun l => (l.n, l.code)),
       lemmas2457.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2517.map (fun l => (l.n, l.code)),
       lemmas2519.map (fun l => (l.n, l.code)),
       lemmas2538.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2551.map (fun l => (l.n, l.code))])
    (refs :=
      [(16, 8), (0, 18), (22, 0), (5, 17), (10, 7), (0, 19), (19, 26), (4, 5), (8, 12), (20, 17),
       (9, 10), (2, 16), (18, 0), (11, 24), (12, 23), (7, 3), (3, 21), (21, 4), (13, 2), (6, 31),
       (23, 1), (1, 28), (14, 20), (15, 24), (17, 21)])
    (imports :=
      [(8, 0o143141310134344410413433340143114110123433410441443240134313410),
       (8, 0o413333240144331110134343410214234320143334110423334440121423210),
       (6, 0o431430040133400310431001340430043340100341310),
       (8, 0o114333410344144130313444430311334130111313110443441140344431430),
       (8, 0o133314410314334330111443110444434140313131430214344120344443130),
       (8, 0o431334340131434310424341340114331210432344140424334340134432210),
       (8, 0o311334430344131130441131440314334430144311110334314430141334310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o431113440314433330244411120444414440233144420313344330143143110),
       (8, 0o321144430131443210131241310344111330434441440334424330143414310),
       (8, 0o441331340311434430134441110413331340144344110311343430134434110),
       (8, 0o441433440113341410431421140343443330143331410433443440141243310),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o411134440433433140331431330441413340141341410334341430143341310),
       (8, 0o314344130344343130331444430133334310134431310144443310113434410),
       (8, 0o414331340434344140113334310413434140131333110441433340134341410),
       (8, 0o333314430141433310423443440433331240144143310414343440143434110),
       (8, 0o432433140343344330312412430133343110143332310443443440114133410),
       (8, 0o314434430344444130414334440113344110313344130314433130244333120),
       (8, 0o333443330143414310133423410134143310143443310313144430134213110),
       (8, 0o134334310331443330411324340413131140431341140344433330333211430),
       (8, 0o124433410113434210413344140314343130141343110433334440444431340),
       (8, 0o433433340331413330441413340311441430333341130443141340133143410),
       (8, 0o143431310314431430333433130413244340134343110441343340131324410),
       (8, 0o411433340343333130344111430343343430144334410143313410233134420)])
    (CycleCode.dead_cons dead551 <|
      CycleCode.dead_cons dead1049 <|
      CycleCode.dead_cons dead1265 <|
      CycleCode.dead_cons dead1517 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1938 <|
      CycleCode.dead_cons dead1989 <|
      CycleCode.dead_cons dead2199 <|
      CycleCode.dead_cons dead2216 <|
      CycleCode.dead_cons dead2245 <|
      CycleCode.dead_cons dead2284 <|
      CycleCode.dead_cons dead2314 <|
      CycleCode.dead_cons dead2363 <|
      CycleCode.dead_cons dead2364 <|
      CycleCode.dead_cons dead2392 <|
      CycleCode.dead_cons dead2394 <|
      CycleCode.dead_cons dead2439 <|
      CycleCode.dead_cons dead2457 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2517 <|
      CycleCode.dead_cons dead2519 <|
      CycleCode.dead_cons dead2538 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2551 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
