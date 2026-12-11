/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part19
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part62
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part105
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part198
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part222
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part223
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part368
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part400
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part449
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part520
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part532
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part543
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part649
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part781
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part947
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part988
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1016
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1036
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1075
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1104
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1123
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1153
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1159
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1311
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1329
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1340
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1358
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1433
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1439
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1454
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1468
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1481
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1507
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1526
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1552
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1554
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1565
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1566
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1580
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1597
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1614
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1619
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1643
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1679
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1683
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1686
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1690
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1691
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1704
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1708
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1754
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1760
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1762
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1763
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1764
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1765
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1767
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1772
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1772. -/
def lemmas1772 : List CycleCode.ChunkLemma :=
  [⟨8, 0o132321210134134310222222320134434210343212330341324430124243410, 0, 1, 3, 3,
    [0x00628637014, 0x10400583417, 0x21026104358, 0x30326308714, 0x40150761384, 0x51648302156,
    0x60301248365, 0x71787104362, 0x81780416325, 0x90441380762, 0xa1421084356, 0xb1618036245,
    0xc0608342165], [0, 1, 2, 0, 3, 4, 0, 3, 5, 5, 6, 6, 7, 1, 8, 7, 9, 10, 10, 11, 12, 12]⟩,
   ⟨8, 0o331344130434311340413411340443334140134433410114143310411134140, 0, 1, 1, 2,
    [0xd0162517384, 0xb0042713568, 0xe0052310678], [0, 1, 2, 2]⟩,
   ⟨8, 0o413442140333311130142433310443443440211432420112143110311341130, 0, 1, 1, 3,
    [0xf0346378501, 0x101153071684, 0x110256407813, 0x120154761380, 0x131648056123], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o144321310431431440331344330414331340314241130431334140131434310, 0, 1, 4, 4,
    [0x140162031584, 0x151242650813, 0x160306138425, 0x171053620148, 0x180064201358,
    0x190556802431, 0x1a1005216348, 0x1b1506852431, 0x1c0036512048, 0x1d0330468125,
    0x1e0052106348], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10]⟩,
   ⟨8, 0o113233410434141140413313340311424130124313110433431240441144340, 0, 1, 3, 3,
    [0x1f0608657214, 0x200116475082, 0x211608765142, 0x220678061524, 0x230543850176], [0, 1, 2, 3,
    4, 2]⟩,
   ⟨8, 0o141413410142413410131321410134442310443141340333134430143243310, 0, 1, 2, 4,
    [0x240151270483, 0x250543875210, 0x261047106238, 0x270104621783, 0x280047152038], [0, 0, 1, 1,
    1, 2, 3, 4]⟩,
   ⟨8, 0o413413240343412130113413410434243140132143310423144340122122210, 0, 1, 3, 3,
    [0x290236412875, 0x2a1454783261, 0x2b0251764823, 0x2c1212376840, 0x2d0504861527,
    0x2e0628053761, 0x2f1536872154, 0x300361748523], [0, 1, 2, 3, 4, 5, 6, 4, 7]⟩,
   ⟨8, 0o141221310141334410221231420433121240433231340431323340134313310, 0, 1, 4, 4,
    [0x311142701683, 0x321126501384, 0x330127061483], [0, 1, 2]⟩,
   ⟨8, 0o114314210433413140143334310413433440131143110144133310123341410, 0, 1, 3, 2,
    [0x340224035861, 0x350573861045, 0x360175401683, 0x371668510374, 0x380638054216], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o143314310214212420413333140433134140134123310144133310132314410, 0, 1, 4, 4,
    [0x391786471053, 0x3a1374168035, 0x3b0337058614, 0x3c0136470185, 0x3d0163045187,
    0x3e0618406735, 0x3f1557864310], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o123443110144333210341143430314444430341431130443314440113441410, 0, 1, 2, 4,
    [0x400463287401, 0x411781370426, 0x421781470326, 0x431464082731, 0x441436780142,
    0x451360728413, 0x461304628713, 0x470786247013], [0, 1, 2, 3, 1, 2, 3, 1, 2, 4, 4, 5, 6, 7, 5,
    6]⟩,
   ⟨8, 0o241341320433241440132141310124333310314422230411414140331434130, 0, 1, 1, 3,
    [0x480506834517, 0x490540821356, 0x4a1354218360, 0x4b0783751460, 0x4c0230145867,
    0x4d0443586071, 0x4e0313058264, 0x4f1506834215, 0x491550823146], [0, 1, 2, 2, 3, 4, 5, 6, 6,
    7, 7, 8]⟩,
   ⟨8, 0o344213130142341410143434410143322410123133410443443240111333410, 0, 1, 4, 2,
    [0x310561854207, 0x501351468270, 0x510165271084, 0x520176102584, 0x531074650218], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o432131440411433340241132120413111440334341130441313340143314410, 0, 1, 2, 4,
    [0x310570836215, 0x510173250186, 0x501330678251, 0x520157012386, 0x531056731208], [0, 1, 2, 3,
    4]⟩]

/-- The networks of the lemmas of part 1772 are well formed and occur in no representation. -/
theorem dead1772 : ∀ p ∈ lemmas1772.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas19.map (fun l => (l.n, l.code)),
       lemmas62.map (fun l => (l.n, l.code)),
       lemmas105.map (fun l => (l.n, l.code)),
       lemmas198.map (fun l => (l.n, l.code)),
       lemmas222.map (fun l => (l.n, l.code)),
       lemmas223.map (fun l => (l.n, l.code)),
       lemmas368.map (fun l => (l.n, l.code)),
       lemmas388.map (fun l => (l.n, l.code)),
       lemmas400.map (fun l => (l.n, l.code)),
       lemmas437.map (fun l => (l.n, l.code)),
       lemmas449.map (fun l => (l.n, l.code)),
       lemmas503.map (fun l => (l.n, l.code)),
       lemmas520.map (fun l => (l.n, l.code)),
       lemmas532.map (fun l => (l.n, l.code)),
       lemmas543.map (fun l => (l.n, l.code)),
       lemmas649.map (fun l => (l.n, l.code)),
       lemmas781.map (fun l => (l.n, l.code)),
       lemmas947.map (fun l => (l.n, l.code)),
       lemmas988.map (fun l => (l.n, l.code)),
       lemmas1016.map (fun l => (l.n, l.code)),
       lemmas1036.map (fun l => (l.n, l.code)),
       lemmas1075.map (fun l => (l.n, l.code)),
       lemmas1104.map (fun l => (l.n, l.code)),
       lemmas1108.map (fun l => (l.n, l.code)),
       lemmas1123.map (fun l => (l.n, l.code)),
       lemmas1153.map (fun l => (l.n, l.code)),
       lemmas1159.map (fun l => (l.n, l.code)),
       lemmas1310.map (fun l => (l.n, l.code)),
       lemmas1311.map (fun l => (l.n, l.code)),
       lemmas1329.map (fun l => (l.n, l.code)),
       lemmas1340.map (fun l => (l.n, l.code)),
       lemmas1358.map (fun l => (l.n, l.code)),
       lemmas1433.map (fun l => (l.n, l.code)),
       lemmas1439.map (fun l => (l.n, l.code)),
       lemmas1454.map (fun l => (l.n, l.code)),
       lemmas1468.map (fun l => (l.n, l.code)),
       lemmas1481.map (fun l => (l.n, l.code)),
       lemmas1507.map (fun l => (l.n, l.code)),
       lemmas1526.map (fun l => (l.n, l.code)),
       lemmas1552.map (fun l => (l.n, l.code)),
       lemmas1554.map (fun l => (l.n, l.code)),
       lemmas1565.map (fun l => (l.n, l.code)),
       lemmas1566.map (fun l => (l.n, l.code)),
       lemmas1580.map (fun l => (l.n, l.code)),
       lemmas1597.map (fun l => (l.n, l.code)),
       lemmas1614.map (fun l => (l.n, l.code)),
       lemmas1619.map (fun l => (l.n, l.code)),
       lemmas1643.map (fun l => (l.n, l.code)),
       lemmas1679.map (fun l => (l.n, l.code)),
       lemmas1683.map (fun l => (l.n, l.code)),
       lemmas1686.map (fun l => (l.n, l.code)),
       lemmas1690.map (fun l => (l.n, l.code)),
       lemmas1691.map (fun l => (l.n, l.code)),
       lemmas1704.map (fun l => (l.n, l.code)),
       lemmas1708.map (fun l => (l.n, l.code)),
       lemmas1754.map (fun l => (l.n, l.code)),
       lemmas1760.map (fun l => (l.n, l.code)),
       lemmas1762.map (fun l => (l.n, l.code)),
       lemmas1763.map (fun l => (l.n, l.code)),
       lemmas1764.map (fun l => (l.n, l.code)),
       lemmas1765.map (fun l => (l.n, l.code)),
       lemmas1767.map (fun l => (l.n, l.code))])
    (refs :=
      [(34, 11), (45, 13), (21, 11), (38, 17), (8, 27), (8, 21), (2, 0), (24, 18), (8, 25),
       (23, 23), (8, 22), (61, 3), (8, 23), (42, 6), (6, 24), (20, 19), (59, 17), (40, 25),
       (44, 11), (54, 21), (59, 18), (36, 8), (14, 17), (26, 22), (19, 31), (31, 24), (1, 11),
       (31, 25), (9, 3), (10, 22), (9, 19), (39, 8), (58, 5), (49, 18), (49, 19), (53, 7),
       (51, 13), (18, 27), (61, 6), (61, 1), (3, 29), (61, 8), (15, 6), (33, 2), (16, 2),
       (27, 23), (17, 18), (7, 9), (13, 18), (57, 29), (30, 6), (0, 12), (52, 2), (52, 1),
       (48, 7), (28, 24), (60, 11), (46, 17), (47, 5), (50, 4), (61, 20), (37, 3), (32, 30),
       (41, 29), (57, 6), (4, 17), (5, 7), (57, 4), (29, 26), (57, 3), (57, 5), (5, 6), (25, 25),
       (22, 28), (11, 29), (12, 10), (25, 26), (25, 27), (57, 15), (61, 15), (56, 25), (43, 28),
       (55, 11), (35, 19)])
    (imports :=
      [(8, 0o113243310411333140414333140334121130212434320143334110433312440),
       (6, 0o122230010133200210143002310420023440100323210),
       (8, 0o143442110434313440133243310342444330124433410212122220113444110),
       (8, 0o134123310444133340313414430321414130233213220123341310433143240),
       (8, 0o231222220241334320113321410344321130434233440112334310324234130),
       (8, 0o313432430141413110443233440312341430421343140242122220143331410),
       (8, 0o144334210343432430313124430413233140142343110424313440122222210),
       (8, 0o144413310122412410133444210343342330144143410343143430132434410),
       (8, 0o444113240313432430341424130434213440311141330423344140222221220),
       (8, 0o413423340431133140133433310324441330244213220123344410133344210),
       (8, 0o433442140143324310434233440311343330124434110232221220114334310),
       (8, 0o413443240411332140433323140341241330141433410423331440222221220),
       (8, 0o334414230144342310134424410343244330312134430324443130122222210),
       (8, 0o341342330314124430431241140432334340321411330142222210134431410),
       (8, 0o314143230111342110344324130414211440111434110323434130222221220),
       (8, 0o343214330342311430424113440211222220113134110344111130331123430),
       (8, 0o341344130131443410141131310234431420144441310344414430113344410),
       (8, 0o313114430314413130434343140113114310324144130334133230143414310),
       (8, 0o113443310333444130424313340134143210133444310313434330134113110),
       (8, 0o231443320114433310414111140432344140144444310113312410233134120),
       (8, 0o411343340334131130414431340131434110344414330133341410131344310),
       (8, 0o144413310314434430313414130314444130313143130313344130134143110),
       (8, 0o114433410313344130144434110143343410133334410133443310144333310),
       (8, 0o431344440143131310314431430431433140143414310334341430141343310),
       (8, 0o341314430134433410343131330144434410134143410314314330143344110),
       (8, 0o414133340114313110431244140334114330134331310443124340133414410),
       (8, 0o341134330143441410334141430413313340144344110324413430131434210),
       (8, 0o133443110333414330141233310144443410143441410333124430114343310),
       (8, 0o131344210434131340314331330414434140313414130344334130121343410),
       (8, 0o441213340314134430314131130334424130433114340433314340134343310),
       (8, 0o134433310434313340131444310143444310134331410423143340133444210),
       (8, 0o311434430421134140411431240133441110333311330414343340144343110),
       (8, 0o413343440314111130344113130144334410143414410333114430441133340),
       (8, 0o431133440143413310114441410334113130434344340133144310143414310),
       (8, 0o441313340333441430141341310441333440341141430343431430131431410),
       (8, 0o334413330114224310433414140131444310441123340343241430134141410),
       (8, 0o314213330331444130133144310414421340423143140213414220134443110),
       (8, 0o111134410243443120431421440413413340132341110334443330143242310),
       (8, 0o133341210431133340114333310444231140321414430311334230223321120),
       (8, 0o433142340434121340411223340311414130344411130442221440231244420),
       (8, 0o141341210341444430331441430123331310343441230321443430124433210),
       (8, 0o343124130414143440431313140433414340113211310234433120113143310),
       (8, 0o114144310413433140231344120212413320144441110334332430133444310),
       (8, 0o413143140314343130432143140414314340134432110123414310113434210),
       (8, 0o344143130113442410341324130314213430132441110143434310212222420),
       (7, 0o144133010134320410134404310443014340310334430103243110),
       (8, 0o323114430341133230122213410113411210433112140434323340143143310),
       (8, 0o423141340133143210144313310141413410344414430331431430133144310),
       (8, 0o144334310343443430311144430113433110432341140314413330133442110),
       (8, 0o411431340243413120411421440133443110434341340411143340133244110),
       (8, 0o414331440134143110422324340143134210434312440131433310343214330),
       (8, 0o233431420311132330411433140343141130343311430441343440142313410),
       (8, 0o141334110441133440133311410413331340243313120124333410113133210),
       (8, 0o311424130133144110423121340133443210133213310434413340114243310),
       (8, 0o142412310133424410433142340133143310123143310432213240134413310),
       (8, 0o331441430224114320443111240143444410123413410431113240344143330),
       (8, 0o214413320321321130344134230133441410133134310143213310131343410),
       (8, 0o211334120111223110441331140343431430144321410434233440113344310),
       (8, 0o431444340411133340131441110223241320314411230344343130133424410),
       (8, 0o341143430341143430342111430323411430243412220113413410343143130),
       (8, 0o443433140112142410313143130341442130143313410433411440112443310),
       (8, 0o421214140441333240131431410433321340314131330444343140113334410),
       (8, 0o431143340142114310113441410234312120142413310343144430134432410),
       (8, 0o332314430414434340211332120131234110341141330434331440144321310),
       (8, 0o431143340314314330141441110322414430313431230443142140134443410),
       (8, 0o311212430341334130314431430143121110334134430132343310444314340),
       (8, 0o313212430341334130434133440133121310134134310432313340444314340),
       (8, 0o341413430311443430231111120231341320343141330343411430343133430),
       (8, 0o332134430114434310314432130231214120133344310334341330144323310),
       (8, 0o414434340132311110314434330213442120134334110344143330331344430),
       (8, 0o343211130311434430441433140233421420334141330431343340314344330),
       (8, 0o121424310341334230144431410344341430134234410114344310434334140),
       (8, 0o114343310333442130213334320131333110141443310143431410132331410),
       (8, 0o312411330113441110334332130432243340114144310331432130431324340),
       (8, 0o121143310233144220334211330413413340131414110433423340134141310),
       (8, 0o112344110331134130411232340114431110443411140334324430114343310),
       (8, 0o411313340334113130413411340143134110244113420423143440233114220),
       (8, 0o111331410333431130244411320412333440124344110331342230141134310),
       (8, 0o131344410433331340411131340124133110444431240224314420341314230),
       (8, 0o113414310344233130433423440141444310231123420324341330133241210),
       (8, 0o311343430432341140313341330144132110143433410133434410141413310),
       (8, 0o133412410344341330144143410312444430123134110432412240141443310),
       (8, 0o331143430413124340144231110434313440314414330413224140144334110),
       (8, 0o343114430314344430114313110443314140313134430314433130244133120)])
    (CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead62 <|
      CycleCode.dead_cons dead105 <|
      CycleCode.dead_cons dead198 <|
      CycleCode.dead_cons dead222 <|
      CycleCode.dead_cons dead223 <|
      CycleCode.dead_cons dead368 <|
      CycleCode.dead_cons dead388 <|
      CycleCode.dead_cons dead400 <|
      CycleCode.dead_cons dead437 <|
      CycleCode.dead_cons dead449 <|
      CycleCode.dead_cons dead503 <|
      CycleCode.dead_cons dead520 <|
      CycleCode.dead_cons dead532 <|
      CycleCode.dead_cons dead543 <|
      CycleCode.dead_cons dead649 <|
      CycleCode.dead_cons dead781 <|
      CycleCode.dead_cons dead947 <|
      CycleCode.dead_cons dead988 <|
      CycleCode.dead_cons dead1016 <|
      CycleCode.dead_cons dead1036 <|
      CycleCode.dead_cons dead1075 <|
      CycleCode.dead_cons dead1104 <|
      CycleCode.dead_cons dead1108 <|
      CycleCode.dead_cons dead1123 <|
      CycleCode.dead_cons dead1153 <|
      CycleCode.dead_cons dead1159 <|
      CycleCode.dead_cons dead1310 <|
      CycleCode.dead_cons dead1311 <|
      CycleCode.dead_cons dead1329 <|
      CycleCode.dead_cons dead1340 <|
      CycleCode.dead_cons dead1358 <|
      CycleCode.dead_cons dead1433 <|
      CycleCode.dead_cons dead1439 <|
      CycleCode.dead_cons dead1454 <|
      CycleCode.dead_cons dead1468 <|
      CycleCode.dead_cons dead1481 <|
      CycleCode.dead_cons dead1507 <|
      CycleCode.dead_cons dead1526 <|
      CycleCode.dead_cons dead1552 <|
      CycleCode.dead_cons dead1554 <|
      CycleCode.dead_cons dead1565 <|
      CycleCode.dead_cons dead1566 <|
      CycleCode.dead_cons dead1580 <|
      CycleCode.dead_cons dead1597 <|
      CycleCode.dead_cons dead1614 <|
      CycleCode.dead_cons dead1619 <|
      CycleCode.dead_cons dead1643 <|
      CycleCode.dead_cons dead1679 <|
      CycleCode.dead_cons dead1683 <|
      CycleCode.dead_cons dead1686 <|
      CycleCode.dead_cons dead1690 <|
      CycleCode.dead_cons dead1691 <|
      CycleCode.dead_cons dead1704 <|
      CycleCode.dead_cons dead1708 <|
      CycleCode.dead_cons dead1754 <|
      CycleCode.dead_cons dead1760 <|
      CycleCode.dead_cons dead1762 <|
      CycleCode.dead_cons dead1763 <|
      CycleCode.dead_cons dead1764 <|
      CycleCode.dead_cons dead1765 <|
      CycleCode.dead_cons dead1767 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
