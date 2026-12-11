/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part355
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part945
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part950
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1104
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1106
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1149
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1263
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1413
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1545
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1966
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2133
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2241
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2276
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2281
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2405
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2419
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2435
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2438
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2500
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2516
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2521
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2523
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2524
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2524. -/
def lemmas2524 : List CycleCode.ChunkLemma :=
  [⟨8, 0o133141310313144330144313110133213410144414310131433410234124320, 0, 1, 4, 2,
    [0x01267531804, 0x10436781540, 0x21375208163, 0x30250217836, 0x41416780523, 0x51264375802,
    0x61073265108, 0x71157263180, 0x80052316708, 0x90678234650, 0xa1545826307], [0, 1, 2, 3, 4, 5,
    6, 7, 8, 9, 10, 0, 1]⟩,
   ⟨8, 0o143434110421333440113143210413341140133333110444313340213433420, 0, 1, 3, 2,
    [0xb0205371842, 0xc1270125834, 0xd0347158302, 0xe0407182534, 0xf1300048270], [0, 1, 0, 2, 3,
    2, 4]⟩,
   ⟨8, 0o113314110311444130114433110433431140133144310234443320114343310, 0, 1, 2, 4,
    [0x101336708514, 0x111403685714, 0x120000260578, 0x131785073614, 0x141004367518], [0, 1, 2, 3,
    4, 2, 0]⟩,
   ⟨8, 0o413412340141314110424423440432141240123134310342142230134213410, 0, 1, 3, 3,
    [0xf1100016082, 0x151412487603, 0x161301768432, 0x170220347816, 0x181628704356,
    0x191400286034, 0x190300268430, 0x1a0658140623, 0x1b0786732104, 0x1c0446785023,
    0x1d1207234861, 0x1e0125036784, 0x1f1242710863], [0, 1, 0, 0, 2, 3, 4, 2, 5, 6, 5, 5, 7, 8, 9,
    10, 11, 12]⟩,
   ⟨8, 0o312243130133441110341442330413423440433441140333443330111443310, 0, 1, 3, 4,
    [0xf1300028410, 0x191100435081, 0x201060215438, 0x211115620483, 0x221784235610,
    0x230042160538, 0x241001647208, 0x250542836501], [0, 0, 0, 0, 1, 2, 2, 3, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 2524 are well formed and occur in no representation. -/
theorem dead2524 : ∀ p ∈ lemmas2524.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas355.map (fun l => (l.n, l.code)),
       lemmas945.map (fun l => (l.n, l.code)),
       lemmas950.map (fun l => (l.n, l.code)),
       lemmas1104.map (fun l => (l.n, l.code)),
       lemmas1106.map (fun l => (l.n, l.code)),
       lemmas1149.map (fun l => (l.n, l.code)),
       lemmas1263.map (fun l => (l.n, l.code)),
       lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1413.map (fun l => (l.n, l.code)),
       lemmas1545.map (fun l => (l.n, l.code)),
       lemmas1966.map (fun l => (l.n, l.code)),
       lemmas2133.map (fun l => (l.n, l.code)),
       lemmas2241.map (fun l => (l.n, l.code)),
       lemmas2276.map (fun l => (l.n, l.code)),
       lemmas2281.map (fun l => (l.n, l.code)),
       lemmas2405.map (fun l => (l.n, l.code)),
       lemmas2419.map (fun l => (l.n, l.code)),
       lemmas2435.map (fun l => (l.n, l.code)),
       lemmas2438.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2500.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2516.map (fun l => (l.n, l.code)),
       lemmas2517.map (fun l => (l.n, l.code)),
       lemmas2519.map (fun l => (l.n, l.code)),
       lemmas2521.map (fun l => (l.n, l.code)),
       lemmas2522.map (fun l => (l.n, l.code)),
       lemmas2523.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 22), (1, 23), (24, 1), (27, 0), (23, 22), (8, 18), (6, 27), (15, 2), (25, 12),
       (17, 14), (22, 6), (16, 12), (24, 8), (18, 21), (27, 2), (19, 0), (3, 26), (27, 5),
       (7, 15), (5, 12), (0, 7), (26, 6), (14, 11), (27, 6), (20, 21), (21, 0), (2, 31), (26, 8),
       (13, 0), (27, 7), (12, 9), (22, 20), (10, 22), (10, 23), (9, 29), (11, 30), (27, 8),
       (4, 30)])
    (imports :=
      [(8, 0o144323110411144440342114130323131430224212220313413230214114120),
       (8, 0o312441430124314110313332230221444120332433230111131310244342120),
       (8, 0o434111140311443330411114140323311130222141220331413230413132340),
       (8, 0o143314310323444430141113210124433410311141230224414120334141230),
       (8, 0o312241330123414110144312210321223430143444210331131430134123310),
       (8, 0o141423110141224410132311410444341340213222420313234130414133140),
       (8, 0o131414410143331310131441410433143340411131340224343120341411230),
       (8, 0o434341140311144330111444110432331140313411330221442120314433230),
       (8, 0o443331140111433410431423140412231340141341110331342430413221340),
       (8, 0o141313310322214430131431210134432310112121310343144130134342410),
       (8, 0o124112410134314210422344340114314210431132140312134330444431140),
       (8, 0o431233440141113310432411440423321340234312220213143320143134110),
       (8, 0o134313410233444320312444330411133140111142110223441120344411230),
       (8, 0o331243130442413340123241410414322240231443120313124330413431140),
       (8, 0o123443310413443240241333120142243410311441430113432110433321140),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o144414310132431410121344310241342220231141420314331330431431140),
       (8, 0o432411340141443310241312420423141440131141210341433330433111440),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o222123120411431240143132110413411440143243110313313430411343140),
       (8, 0o343141230314141430141413110143214410134411410321443330321124230),
       (8, 0o424211240411431240143134110214221420343143130311314430421323140),
       (8, 0o143414310214224420324313130331444230113124310344231130134143410),
       (8, 0o413143340313314130441213140312413430124431110333122230134144310),
       (8, 0o313413430141143110443133440142341410333113430213412320143333110),
       (6, 0o343140030341400430313003430410011140300443130),
       (8, 0o144214210313442430211324120143423110443141440314433430122243110),
       (8, 0o112433110413144140412332140123443110343312230123433410114343210),
       (8, 0o431413440411431340213141120334241130242143320433314440141422310),
       (8, 0o434143140134132310143444310321214430132413210443341340112422410),
       (8, 0o441314340221134420343311230142431410444113440134332410134144310),
       (8, 0o442113340143341410242332420141213410434132440323431330131324210),
       (8, 0o133144110413344340411333140344313130434431440314434330114334110),
       (8, 0o334143430113443310314244130413313140344444130133423410143434310),
       (8, 0o131443410134443310313441330344444130133443410313444330143443110),
       (8, 0o133434310343144330414343440113243110433314140414433340134423110),
       (7, 0o344413030443110440213304420311043130430113140403131340),
       (8, 0o144334310444133440133344410343334330114313410444333140133434410)])
    (CycleCode.dead_cons dead355 <|
      CycleCode.dead_cons dead945 <|
      CycleCode.dead_cons dead950 <|
      CycleCode.dead_cons dead1104 <|
      CycleCode.dead_cons dead1106 <|
      CycleCode.dead_cons dead1149 <|
      CycleCode.dead_cons dead1263 <|
      CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1413 <|
      CycleCode.dead_cons dead1545 <|
      CycleCode.dead_cons dead1966 <|
      CycleCode.dead_cons dead2133 <|
      CycleCode.dead_cons dead2241 <|
      CycleCode.dead_cons dead2276 <|
      CycleCode.dead_cons dead2281 <|
      CycleCode.dead_cons dead2405 <|
      CycleCode.dead_cons dead2419 <|
      CycleCode.dead_cons dead2435 <|
      CycleCode.dead_cons dead2438 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2500 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2516 <|
      CycleCode.dead_cons dead2517 <|
      CycleCode.dead_cons dead2519 <|
      CycleCode.dead_cons dead2521 <|
      CycleCode.dead_cons dead2522 <|
      CycleCode.dead_cons dead2523 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
