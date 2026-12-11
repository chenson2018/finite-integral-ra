/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part142
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part305
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part335
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part403
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part436
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part506
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part600
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part840
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1047
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1100
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1134
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1152
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1181
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1195
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1239
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1276
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1281
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1322
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1370
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1438
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1470
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1625
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1664
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1667
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1668
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1670
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1671
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1677
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1682
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1707
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1707. -/
def lemmas1707 : List CycleCode.ChunkLemma :=
  [⟨8, 0o313441330143144110143333410113143410333413130441433340134313410, 0, 1, 3, 2,
    [0x00786245731, 0x10332458671, 0x21678526130, 0x30554836271], [0, 1, 2, 3]⟩,
   ⟨8, 0o431144340143134310134441410323313330344414230334343430134434310, 0, 1, 2, 4,
    [0x40412086573, 0x51276325810, 0x60331708562, 0x70350368217, 0x80628506137], [0, 1, 2, 3, 0,
    1, 4]⟩,
   ⟨8, 0o131434410343233330341441430344343430112321410334344130143432310, 0, 1, 4, 3,
    [0x90310768425, 0xa0275014862, 0xb0516825074, 0xc1501875426, 0xd0526845710, 0xe1787542613],
    [0, 1, 2, 3, 4, 0, 1, 2, 3, 5]⟩,
   ⟨8, 0o331441130143144310444331440113343410214414120411433140214334120, 0, 1, 4, 2,
    [0xf0073462158, 0x100532847065, 0x110024650738, 0x121628736540], [0, 1, 2, 3]⟩,
   ⟨8, 0o122212410332444230411342340143122110444141440332433430144414310, 0, 1, 3, 4,
    [0x131410384572, 0x140525834017], [0, 1]⟩,
   ⟨8, 0o144413310114434410312434130114444110231142120133344310134341310, 0, 1, 4, 2,
    [0x150678564021, 0x160354078621, 0x170205674821, 0x181305748612, 0x191404682715,
    0x131110453687], [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o413443140133114110242433320414343440134412110423144340414334240, 0, 1, 3, 3,
    [0x1a0618364270, 0x1b0668314207], [0, 1]⟩,
   ⟨8, 0o241421220414413440131341110343344330144241410431133440123434310, 0, 1, 3, 2,
    [0x1c0531856420, 0x1d0781324650, 0x1e1032146508, 0x1f1784651320, 0x201063514208,
    0x211225346801, 0x220271430825, 0x231780437152, 0x241783625410], [0, 0, 0, 1, 1, 1, 2, 2, 3,
    3, 4, 5, 5, 6, 7, 8]⟩,
   ⟨8, 0o213144320131213110141343310434411440133421310314134330133443110, 0, 1, 3, 2,
    [0x251115732084, 0x260628453710, 0x270658472310], [0, 1, 0, 1, 2]⟩,
   ⟨8, 0o123114110144433210334433430113414310344144130334343430113344310, 0, 1, 3, 2,
    [0x61360518243, 0x71321648305, 0x81638214065, 0x41403184256, 0x50254632801], [0, 0, 1, 1, 2,
    2, 3, 3, 4, 4]⟩,
   ⟨8, 0o314314330311434130134444110312331330131144110334342330134431310, 0, 1, 4, 2,
    [0x281527815036], [0]⟩,
   ⟨8, 0o213344120332113130433423340143432310432413440324143330113242210, 0, 1, 4, 4,
    [0x290100702683, 0x2a0202574831], [0, 1, 1]⟩]

/-- The networks of the lemmas of part 1707 are well formed and occur in no representation. -/
theorem dead1707 : ∀ p ∈ lemmas1707.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas142.map (fun l => (l.n, l.code)),
       lemmas303.map (fun l => (l.n, l.code)),
       lemmas305.map (fun l => (l.n, l.code)),
       lemmas335.map (fun l => (l.n, l.code)),
       lemmas378.map (fun l => (l.n, l.code)),
       lemmas403.map (fun l => (l.n, l.code)),
       lemmas436.map (fun l => (l.n, l.code)),
       lemmas506.map (fun l => (l.n, l.code)),
       lemmas588.map (fun l => (l.n, l.code)),
       lemmas600.map (fun l => (l.n, l.code)),
       lemmas840.map (fun l => (l.n, l.code)),
       lemmas1047.map (fun l => (l.n, l.code)),
       lemmas1100.map (fun l => (l.n, l.code)),
       lemmas1134.map (fun l => (l.n, l.code)),
       lemmas1152.map (fun l => (l.n, l.code)),
       lemmas1181.map (fun l => (l.n, l.code)),
       lemmas1195.map (fun l => (l.n, l.code)),
       lemmas1239.map (fun l => (l.n, l.code)),
       lemmas1276.map (fun l => (l.n, l.code)),
       lemmas1281.map (fun l => (l.n, l.code)),
       lemmas1322.map (fun l => (l.n, l.code)),
       lemmas1370.map (fun l => (l.n, l.code)),
       lemmas1438.map (fun l => (l.n, l.code)),
       lemmas1470.map (fun l => (l.n, l.code)),
       lemmas1613.map (fun l => (l.n, l.code)),
       lemmas1625.map (fun l => (l.n, l.code)),
       lemmas1656.map (fun l => (l.n, l.code)),
       lemmas1658.map (fun l => (l.n, l.code)),
       lemmas1664.map (fun l => (l.n, l.code)),
       lemmas1667.map (fun l => (l.n, l.code)),
       lemmas1668.map (fun l => (l.n, l.code)),
       lemmas1670.map (fun l => (l.n, l.code)),
       lemmas1671.map (fun l => (l.n, l.code)),
       lemmas1677.map (fun l => (l.n, l.code)),
       lemmas1682.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 7), (34, 6), (7, 11), (14, 29), (25, 6), (1, 15), (28, 4), (5, 7), (23, 3), (11, 31),
       (27, 30), (3, 16), (20, 4), (29, 25), (30, 17), (9, 23), (2, 27), (12, 31), (31, 12),
       (34, 10), (16, 6), (10, 11), (17, 11), (24, 10), (10, 12), (10, 13), (8, 12), (33, 28),
       (18, 25), (21, 26), (18, 26), (19, 22), (15, 13), (21, 27), (13, 11), (32, 26), (6, 7),
       (28, 3), (4, 13), (4, 14), (34, 17), (26, 28), (22, 0)])
    (imports :=
      [(8, 0o412211240141334110134342410131321310143134310411331440324433130),
       (8, 0o314134330131144110134334310111311310442314140344431430134332410),
       (8, 0o113413410213214120414343140134343110343124330413134440444433140),
       (8, 0o124131310314133230141424110334314430134311310441344340133234410),
       (8, 0o314344430311443130244344120422131440143444210334432430143413310),
       (8, 0o313443430411343140441333140314441430233431120323434330143343210),
       (8, 0o414133340414433140323444130244314220141343410143344410133431410),
       (8, 0o431144340442313340313411430413412140143433110344143430433143440),
       (8, 0o343133430124413410414333240414314140334344130443134340143334410),
       (8, 0o143343410434334440131333310142334310141431410433332440144331310),
       (8, 0o344131330443131440134334410433313340144314310441333440231334420),
       (8, 0o333414430123314310414333240133443110433134340434133340144343310),
       (8, 0o133344410433344340114333310414133140414434140334434130244314320),
       (8, 0o244133320443133440313344430314313130344313130443334440133434410),
       (8, 0o414334340414133140414334140333434130241314320444333440133341410),
       (8, 0o413413240132142110413413340141242110442113440323441430122122210),
       (8, 0o211443420414114140314131130134444110133414310433114340144343310),
       (8, 0o114142410443113140143314410334313430144413310422134440143134210),
       (8, 0o332131130222113320344112230431312440133314310341111330413133440),
       (8, 0o133442410341334330411233440111341110323431130212321220144333110),
       (8, 0o144433110414432440313414130144244110132343410143344310212122420),
       (8, 0o141431310131432410133241310144341310414343440311324130132434110),
       (8, 0o334112430441114340344314430311311430332114130432131340144132310),
       (8, 0o343443130143124410113433410411343140214413120323241130114334210),
       (8, 0o443331440341132430311413430113131110223311120431343240142113310),
       (8, 0o333441430111334310231413120312341330112431110431342140344132330),
       (8, 0o331443430131343310341441330314441430133431110423444340143443210),
       (8, 0o331314430134334310341441330444334440133131410244344320144433410),
       (8, 0o413431440231341120112233310411441140143332110431421440341343330),
       (8, 0o212221320443131140134342410441323340113214410431331140431433340),
       (8, 0o134343110333142330414124340114233110343414130313414430412223140),
       (8, 0o214212420114434110313344130441324140331143430132331310444431340),
       (8, 0o331134330434131340411341340431214140342311330424331440431422240),
       (8, 0o113334310413134140431333140124433310141311210424334440134341210),
       (8, 0o114212410341243130332414430411321340334122130412441340143134110),
       (8, 0o421221340432134240414131340334122130132214310431314340134312310),
       (8, 0o113422410314433130331143130133444310143241310442313440143443410),
       (8, 0o434412340131341310134244310141341310124134410432421240131434310),
       (8, 0o231143120131423310143441310413411440133443110433243340113443310),
       (8, 0o311143430143123110334441430414313340131414110333244330143431310),
       (8, 0o144341310331444430213144320314431130344443130131414410134444310),
       (6, 0o142230010234200420114002310420024140100324210),
       (8, 0o221442120344443230141341410323444430313441230142433110313443430)])
    (CycleCode.dead_cons dead142 <|
      CycleCode.dead_cons dead303 <|
      CycleCode.dead_cons dead305 <|
      CycleCode.dead_cons dead335 <|
      CycleCode.dead_cons dead378 <|
      CycleCode.dead_cons dead403 <|
      CycleCode.dead_cons dead436 <|
      CycleCode.dead_cons dead506 <|
      CycleCode.dead_cons dead588 <|
      CycleCode.dead_cons dead600 <|
      CycleCode.dead_cons dead840 <|
      CycleCode.dead_cons dead1047 <|
      CycleCode.dead_cons dead1100 <|
      CycleCode.dead_cons dead1134 <|
      CycleCode.dead_cons dead1152 <|
      CycleCode.dead_cons dead1181 <|
      CycleCode.dead_cons dead1195 <|
      CycleCode.dead_cons dead1239 <|
      CycleCode.dead_cons dead1276 <|
      CycleCode.dead_cons dead1281 <|
      CycleCode.dead_cons dead1322 <|
      CycleCode.dead_cons dead1370 <|
      CycleCode.dead_cons dead1438 <|
      CycleCode.dead_cons dead1470 <|
      CycleCode.dead_cons dead1613 <|
      CycleCode.dead_cons dead1625 <|
      CycleCode.dead_cons dead1656 <|
      CycleCode.dead_cons dead1658 <|
      CycleCode.dead_cons dead1664 <|
      CycleCode.dead_cons dead1667 <|
      CycleCode.dead_cons dead1668 <|
      CycleCode.dead_cons dead1670 <|
      CycleCode.dead_cons dead1671 <|
      CycleCode.dead_cons dead1677 <|
      CycleCode.dead_cons dead1682 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
