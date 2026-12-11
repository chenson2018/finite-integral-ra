/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part366
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part682
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part683
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part775
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part841
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part844
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part998
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1053
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1107
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1163
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1240
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1249
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1250
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1268
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1347
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1361
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1419
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1422
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1463
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1508
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1513
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1561
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1572
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1596
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1682
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1697
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1748
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1808
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1869
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1904
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1921
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1934
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1945
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1953
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1968
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1969
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1970
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1988
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2001
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2002
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2026
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2056
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2078
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2085
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2117
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2141
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2209
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2230
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2232
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2232. -/
def lemmas2232 : List CycleCode.ChunkLemma :=
  [⟨8, 0o134313210334332330411424340341234130341131430413341440122221110, 0, 1, 4, 4,
    [0x01534815267, 0x11367038514, 0x20426781403], [0, 1, 2]⟩,
   ⟨8, 0o313244430142134110143443410143122410112413410334343130144412310, 0, 1, 3, 4,
    [0x31300028610, 0x31100001482, 0x41115072486, 0x50116230487, 0x60467485210, 0x70112403786,
    0x80043071268, 0x91500841062, 0xa1142710386], [0, 1, 0, 2, 3, 4, 5, 6, 7, 2, 8]⟩,
   ⟨8, 0o111333410444333140321131430314134230143331110443314440143313410, 0, 1, 2, 4,
    [0xb1324378601], [0, 0]⟩,
   ⟨8, 0o131243410431433340123441310414421240222443120313344230143442110, 0, 1, 3, 4,
    [0xc1073651048, 0x91500821076, 0xd0264375810, 0xe1442780136, 0xf0170165483, 0x101067104258,
    0x60475284610], [0, 1, 2, 3, 4, 0, 5, 6]⟩,
   ⟨8, 0o114443310311434130234144120323141330344444230333313430134414310, 0, 1, 3, 4,
    [0x91200632810, 0x30200036810, 0x30100010583, 0x61618725036, 0x90500850163, 0x31300078610,
    0x110151347682, 0x90500873610, 0x121003564128], [0, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 3,
    4, 5, 6, 7, 8, 5, 7]⟩,
   ⟨8, 0o441114340114433410432341140343114330344142430314333430133414110, 0, 1, 2, 3,
    [0xb0364578301], [0, 0, 0]⟩,
   ⟨8, 0o113313410431441140122213310144331210344142430333424430141134310, 0, 1, 2, 4,
    [0xb1336478201], [0, 0, 0]⟩,
   ⟨8, 0o311134430321143130334341230412311340444314140334432430143434310, 0, 1, 4, 2,
    [0x130442587610], [0]⟩,
   ⟨8, 0o431431340313434330314141130212343120143344110411312440334433130, 0, 1, 4, 4,
    [0x90200176820, 0x60628563071], [0, 1]⟩,
   ⟨8, 0o143124210112433410414343140433212140132244310434333340123422310, 0, 1, 4, 4,
    [0x30400085210, 0x131678546201, 0x141360418732, 0x151246710823, 0x160261540832], [0, 0, 1, 2,
    3, 4]⟩,
   ⟨8, 0o342143430133414410142332310412413440143442110323132430144343210, 0, 1, 4, 4,
    [0x171638120765, 0x181782071365, 0x191464783105, 0x1a0787310265, 0x1b0051032768,
    0x1c1618037265, 0x1d0787012365], [0, 1, 2, 0, 1, 3, 4, 5, 6]⟩,
   ⟨8, 0o331444330121341310131441210322341330134431210334442330131434310, 0, 1, 4, 2,
    [0x1e1432586147, 0x1f1115670382, 0x200787254031, 0x211638071625, 0x221270163852,
    0x231106521387, 0x241041320578], [0, 1, 2, 2, 2, 3, 4, 5, 6, 6]⟩,
   ⟨8, 0o113433210334433130434243340414244340331344130433324340123421310, 0, 1, 4, 4,
    [0x251307358264, 0x261572843615, 0x31300048276, 0x271441082367], [0, 1, 2, 3]⟩,
   ⟨8, 0o341344130424133440233131220221334320411413240324311130213331220, 0, 1, 4, 1,
    [0x280432187065], [0]⟩,
   ⟨8, 0o441333140314344430114331110442334140123334410143432210114333410, 0, 1, 4, 3,
    [0x291782463507, 0x2a0782570364, 0x30400082570, 0x2b1525863401, 0x2c0250327846,
    0x2d1006734128, 0x2e0003546728, 0x2f1784327610, 0x300020745368, 0x31400085621, 0x310235672810,
    0x320325308764], [0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 9, 9, 10, 11]⟩,
   ⟨8, 0o244132120414133440313444130444314140134313410132344310113434310, 0, 1, 3, 2,
    [0xb0362438510, 0x331324658307], [0, 0, 0, 1]⟩,
   ⟨8, 0o143324410244313420411123440113434110343231130424113440143243210, 0, 1, 3, 3,
    [0x340787234601, 0x350237264801, 0x361532847610, 0x371231462870, 0x380430584176,
    0x391678243601, 0x3a0123054187, 0x3b1618350476, 0x3c1780316745, 0x3d1115034687,
    0x3e1153041786, 0x3f1056104378, 0x400335018472, 0x1a1783410267, 0x411628341076,
    0x170648120367, 0x420231054867, 0x180782031467, 0x431041603578, 0x441115304687,
    0x1b1071042368, 0x450334768120, 0x1d1783012467], [0, 1, 2, 3, 0, 1, 4, 2, 5, 6, 7, 8, 5, 9,
    10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 15, 19, 17, 20, 21, 22, 21, 8, 9, 10]⟩]

/-- The networks of the lemmas of part 2232 are well formed and occur in no representation. -/
theorem dead2232 : ∀ p ∈ lemmas2232.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas366.map (fun l => (l.n, l.code)),
       lemmas424.map (fun l => (l.n, l.code)),
       lemmas682.map (fun l => (l.n, l.code)),
       lemmas683.map (fun l => (l.n, l.code)),
       lemmas775.map (fun l => (l.n, l.code)),
       lemmas841.map (fun l => (l.n, l.code)),
       lemmas844.map (fun l => (l.n, l.code)),
       lemmas998.map (fun l => (l.n, l.code)),
       lemmas1053.map (fun l => (l.n, l.code)),
       lemmas1107.map (fun l => (l.n, l.code)),
       lemmas1108.map (fun l => (l.n, l.code)),
       lemmas1163.map (fun l => (l.n, l.code)),
       lemmas1240.map (fun l => (l.n, l.code)),
       lemmas1249.map (fun l => (l.n, l.code)),
       lemmas1250.map (fun l => (l.n, l.code)),
       lemmas1268.map (fun l => (l.n, l.code)),
       lemmas1347.map (fun l => (l.n, l.code)),
       lemmas1361.map (fun l => (l.n, l.code)),
       lemmas1419.map (fun l => (l.n, l.code)),
       lemmas1422.map (fun l => (l.n, l.code)),
       lemmas1463.map (fun l => (l.n, l.code)),
       lemmas1503.map (fun l => (l.n, l.code)),
       lemmas1508.map (fun l => (l.n, l.code)),
       lemmas1513.map (fun l => (l.n, l.code)),
       lemmas1561.map (fun l => (l.n, l.code)),
       lemmas1572.map (fun l => (l.n, l.code)),
       lemmas1596.map (fun l => (l.n, l.code)),
       lemmas1682.map (fun l => (l.n, l.code)),
       lemmas1697.map (fun l => (l.n, l.code)),
       lemmas1748.map (fun l => (l.n, l.code)),
       lemmas1808.map (fun l => (l.n, l.code)),
       lemmas1869.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1904.map (fun l => (l.n, l.code)),
       lemmas1921.map (fun l => (l.n, l.code)),
       lemmas1934.map (fun l => (l.n, l.code)),
       lemmas1945.map (fun l => (l.n, l.code)),
       lemmas1953.map (fun l => (l.n, l.code)),
       lemmas1968.map (fun l => (l.n, l.code)),
       lemmas1969.map (fun l => (l.n, l.code)),
       lemmas1970.map (fun l => (l.n, l.code)),
       lemmas1988.map (fun l => (l.n, l.code)),
       lemmas2001.map (fun l => (l.n, l.code)),
       lemmas2002.map (fun l => (l.n, l.code)),
       lemmas2026.map (fun l => (l.n, l.code)),
       lemmas2056.map (fun l => (l.n, l.code)),
       lemmas2078.map (fun l => (l.n, l.code)),
       lemmas2085.map (fun l => (l.n, l.code)),
       lemmas2117.map (fun l => (l.n, l.code)),
       lemmas2141.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2201.map (fun l => (l.n, l.code)),
       lemmas2209.map (fun l => (l.n, l.code)),
       lemmas2229.map (fun l => (l.n, l.code)),
       lemmas2230.map (fun l => (l.n, l.code))])
    (refs :=
      [(31, 22), (53, 22), (4, 16), (32, 5), (26, 16), (37, 0), (53, 25), (45, 7), (41, 16),
       (50, 0), (0, 13), (53, 29), (17, 4), (23, 19), (13, 30), (10, 12), (16, 11), (15, 18),
       (30, 23), (53, 28), (7, 3), (7, 4), (3, 13), (38, 21), (38, 22), (25, 22), (39, 22),
       (46, 27), (39, 23), (53, 31), (2, 13), (34, 29), (54, 3), (52, 16), (42, 22), (29, 12),
       (28, 20), (54, 7), (49, 17), (14, 4), (54, 8), (20, 25), (44, 11), (27, 13), (20, 27),
       (12, 17), (8, 28), (6, 28), (24, 14), (53, 5), (40, 4), (51, 24), (22, 0), (18, 3),
       (21, 18), (9, 0), (35, 11), (11, 19), (35, 10), (33, 4), (43, 5), (5, 30), (21, 16),
       (1, 16), (47, 30), (19, 23), (35, 12), (36, 1), (5, 31), (48, 12)])
    (imports :=
      [(8, 0o443143440113343410312133130334413130144432310413414440143344110),
       (8, 0o123144410243443220132123410413413340132442110334413330143242310),
       (8, 0o313441330143324110134233410414243340114434110231224120134324310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o313443430314141130341433130341444430331411430433441340141341310),
       (8, 0o331134430124433310134441210211214320134344110334341330143424310),
       (8, 0o344113430311444430314314130344311130344144430333434430144134310),
       (8, 0o331144330431441340113141310243411120232443420134413310131442310),
       (8, 0o113344110221123120413433240443331140334413430144243310113334410),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o344114330344131430332144430113414310243112120424313440431443240),
       (8, 0o114143310412313140443434140313412430123433110443143240133343410),
       (8, 0o214431120122231110344434230331142430133324310341341330411313440),
       (8, 0o311443330411344140221221120343441230144431410433423440134244310),
       (8, 0o114333410311423130134214110431331340124344310243221220143134410),
       (8, 0o431314240134432310344421330434134440132144310344344330122212410),
       (8, 0o144433310431344440134334310313441330114334110443433140134344410),
       (8, 0o132134410433343340341332330411213440144331110344431430143324410),
       (8, 0o333114430414344340421333140143314210421131440434433240144331310),
       (8, 0o134122310413133340313344130142413110344213430432332440133444310),
       (8, 0o414312340213224120414344140334333130134124310122234310134434210),
       (8, 0o144214310144332410322214430133424210342132330434323440132142310),
       (8, 0o311342430331434130443141340214331420423443140432314240144433310),
       (8, 0o131414310333413330414141340233243120334144330434113340133424310),
       (8, 0o334312330234132320314344330414334140314114130432334140132434310),
       (8, 0o442413140223231420414332240133143110343124330143333410411313440),
       (8, 0o134441410134434310431344340131344310243441320421331440144433210),
       (8, 0o334241430143314310324444430113323210444434140331143430144434310),
       (8, 0o313441430341323130432343440114341310343432130321234430143433210),
       (8, 0o344432430434134440123434310341344230142313410342341430144332410),
       (8, 0o142144310114423410213142120124114110324443230234214220133414310),
       (8, 0o333142430143421310411243440431313140334441330212221320141434110),
       (8, 0o112443210431344140123132310143441210332433430413413340324342130),
       (8, 0o133411410312241330411433140343442130343121430411443440141343110),
       (8, 0o434314340113334310342344130121433410141132210244331420134441410),
       (8, 0o134133410143124310134144410414313340423314140233214220144433310),
       (8, 0o242411420441332440134322410413441340343134130421333440142243210),
       (8, 0o213344220311414130414333140234331120142444310314134430424332140),
       (8, 0o434314140414333340111314110343334130344131430444333440213134420),
       (8, 0o321134430133444210341421330413313440434341140334443330144234310),
       (8, 0o412314340324213130142312210141334410134122410334131330433134340),
       (8, 0o141413110341334430131411410343341330144131410433343440114134310),
       (8, 0o112431310434134140431312340134144310343311330441334440134113410),
       (8, 0o314133130141144110444344440313311430342314130423433440114432210),
       (8, 0o314441330341434130133444410314341330114443110311344130134434110),
       (8, 0o314413330331341130414424340321441130234134220143441310131244410),
       (8, 0o333414430144313310134443410114344310433134140314144330143433110),
       (8, 0o414114340331124130143244310441311440341113430334221430134431310),
       (8, 0o434413340133344310143424310141343410134133410413441340134234110),
       (8, 0o143132310344433430431443440313114330314341130342343130133414410),
       (8, 0o414333440134431110333444330414334340213343120413344140141433110),
       (8, 0o314314430141343110323424430313331230144133110314443430143234110),
       (8, 0o411413340233144120313241330143443110443113440313423430134443110),
       (8, 0o334113430213144320311244130423113140443111240333423430144413310),
       (8, 0o411433440112432110332441130434342340133342310143344310142433410),
       (8, 0o313414430413431140313433130411443140122143110444341240341342430),
       (8, 0o311143430234143120341421330433214440334411330413443340143224110),
       (8, 0o324413330133144210144234310133443410343114330413423440134343110),
       (8, 0o321141230311443230241341120412411440343441130341432430123443410),
       (8, 0o431143140324332330141431210233214420334431330433343340112324310),
       (8, 0o434143440414332340334114130134114310132434310433314340342112330),
       (8, 0o113414310213243120434433140133443310334124330214443320133344110),
       (8, 0o123134210413433240313443130443313140341343430414343440223431120),
       (8, 0o212313420143312110143342410343433430143133410433133440342443330),
       (8, 0o134113310212441320134424110334412330413144340313444130231243120),
       (8, 0o441322440134412410134431310434334340131244310342144330142331410),
       (8, 0o431144340113314310243341120412413440143433110214132420134443110),
       (8, 0o433134140113134310432123140423413340143312210324313430114243210),
       (8, 0o131414310123243310413341240344343130314123430214434120133434110),
       (8, 0o134443310344314330114244410213344120333434130413123340234433120)])
    (CycleCode.dead_cons dead366 <|
      CycleCode.dead_cons dead424 <|
      CycleCode.dead_cons dead682 <|
      CycleCode.dead_cons dead683 <|
      CycleCode.dead_cons dead775 <|
      CycleCode.dead_cons dead841 <|
      CycleCode.dead_cons dead844 <|
      CycleCode.dead_cons dead998 <|
      CycleCode.dead_cons dead1053 <|
      CycleCode.dead_cons dead1107 <|
      CycleCode.dead_cons dead1108 <|
      CycleCode.dead_cons dead1163 <|
      CycleCode.dead_cons dead1240 <|
      CycleCode.dead_cons dead1249 <|
      CycleCode.dead_cons dead1250 <|
      CycleCode.dead_cons dead1268 <|
      CycleCode.dead_cons dead1347 <|
      CycleCode.dead_cons dead1361 <|
      CycleCode.dead_cons dead1419 <|
      CycleCode.dead_cons dead1422 <|
      CycleCode.dead_cons dead1463 <|
      CycleCode.dead_cons dead1503 <|
      CycleCode.dead_cons dead1508 <|
      CycleCode.dead_cons dead1513 <|
      CycleCode.dead_cons dead1561 <|
      CycleCode.dead_cons dead1572 <|
      CycleCode.dead_cons dead1596 <|
      CycleCode.dead_cons dead1682 <|
      CycleCode.dead_cons dead1697 <|
      CycleCode.dead_cons dead1748 <|
      CycleCode.dead_cons dead1808 <|
      CycleCode.dead_cons dead1869 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1904 <|
      CycleCode.dead_cons dead1921 <|
      CycleCode.dead_cons dead1934 <|
      CycleCode.dead_cons dead1945 <|
      CycleCode.dead_cons dead1953 <|
      CycleCode.dead_cons dead1968 <|
      CycleCode.dead_cons dead1969 <|
      CycleCode.dead_cons dead1970 <|
      CycleCode.dead_cons dead1988 <|
      CycleCode.dead_cons dead2001 <|
      CycleCode.dead_cons dead2002 <|
      CycleCode.dead_cons dead2026 <|
      CycleCode.dead_cons dead2056 <|
      CycleCode.dead_cons dead2078 <|
      CycleCode.dead_cons dead2085 <|
      CycleCode.dead_cons dead2117 <|
      CycleCode.dead_cons dead2141 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2201 <|
      CycleCode.dead_cons dead2209 <|
      CycleCode.dead_cons dead2229 <|
      CycleCode.dead_cons dead2230 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
