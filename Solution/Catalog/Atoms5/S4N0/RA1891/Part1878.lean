/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part41
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part84
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part124
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part134
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part205
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part321
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part322
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part372
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part482
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part573
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part580
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part581
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part595
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part629
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part669
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part676
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part683
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part749
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part822
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part836
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1000
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1077
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1091
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1095
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1116
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1170
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1202
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1215
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1223
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1238
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1328
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1343
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1353
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1385
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1387
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1465
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1489
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1492
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1506
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1507
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1526
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1537
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1562
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1568
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1596
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1637
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1638
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1712
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1724
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1742
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1757
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1780
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1835
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1848
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1859
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1863
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1866
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1867
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1868
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1869
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1870
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1871
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1872
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1878
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1878. -/
def lemmas1878 : List CycleCode.ChunkLemma :=
  [⟨8, 0o231443420132424310413131340233442120132443310413213340144342110, 0, 1, 3, 4,
    [0x00373428510, 0x11001423578, 0x21784573210, 0x30020541378, 0x41012405378, 0x51172415086,
    0x61537854210, 0x70464185372, 0x80784573201, 0x91065021478, 0xa1027064158, 0xb0152014687,
    0xc0787350421, 0xd0104321587, 0xe1628047135], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12,
    13, 14]⟩,
   ⟨8, 0o343114430442113440123333410434412240313113330444134140243343420, 0, 1, 4, 2,
    [0xf0152437680, 0x100445287610, 0x111786574201], [0, 1, 2]⟩,
   ⟨8, 0o143134310113443410434113140123213310334344230144413310333124430, 0, 1, 4, 4,
    [0x121207613852, 0x131503857621, 0x141658670321], [0, 1, 2]⟩,
   ⟨8, 0o143413410441443440323133430311141230141143110343411430443311440, 0, 1, 3, 3,
    [0x130506847251, 0x120207216845, 0x140648270651], [0, 1, 2]⟩,
   ⟨8, 0o413434240413412140112243110443243140132342410314123330222422120, 0, 1, 3, 3,
    [0x151608642371, 0x161638265741, 0x171678652314, 0x181214367820, 0x191513847620,
    0x1a0787423516], [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o314414330414344140414334140133444110113134310444433140134343410, 0, 1, 2, 4,
    [0x1b0304758216, 0x1c1567815204, 0x1d0787250461, 0x1e0267125840, 0x1f1784162705,
    0x201157421386, 0x211207125846], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o423311240413142240334143130143333310141114410331413430122431310, 0, 1, 4, 3,
    [0x220064103258, 0x231120463185, 0x241342568310, 0x251120463185, 0x260345238601,
    0x270424680531], [0, 1, 2, 2, 3, 3, 4, 5]⟩,
   ⟨8, 0o314143330411341140134134110314311330434434140333414330131334310, 0, 1, 4, 4,
    [0x280203164872, 0x291071460328, 0x2a1414583270, 0x2b1213064827, 0x2c1534806172,
    0x2d1785730124, 0x2e0507843612, 0x2f1618436027], [0, 1, 1, 2, 1, 3, 4, 5, 6, 7]⟩,
   ⟨8, 0o113444210413443140133143110434243340134443310314414330123424110, 0, 1, 4, 4,
    [0x300363278415, 0x270365718243], [0, 1]⟩,
   ⟨8, 0o141443310331443430231341320211241320214441120313431130133424110, 0, 1, 4, 2,
    [0x310251367802, 0x320556871320, 0x330628765301, 0x341020675418, 0x350608674125,
    0x361272053861, 0x370668537210], [0, 1, 2, 3, 4, 2, 4, 5, 6, 5]⟩,
   ⟨8, 0o142434310141432410133142410124241310134343210444314340132424410, 0, 1, 3, 3,
    [0x381035612078, 0x390123051687, 0x3a1102135487, 0x3b1075124308], [0, 1, 2, 3]⟩,
   ⟨8, 0o414332440311413130434244140332331330424344340212122220143434110, 0, 1, 3, 3,
    [0x3c0263745802, 0x3d0143052786, 0x3e0103264185, 0x3f0780643257, 0x400363478520,
    0x3f0785634702], [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o422344340243133220411232440114133110344411130344324430133314410, 0, 1, 2, 4,
    [0x411507853162, 0x421781730526, 0x431351378026], [0, 1, 2]⟩,
   ⟨8, 0o123314310411431240131433110223231320434141240334343330131324310, 0, 1, 4, 2,
    [0x440203542810, 0x450203124867, 0x460434280567, 0x471786342501, 0x480336428501,
    0x490668523401, 0x4a0136025481, 0x4b0334028651, 0x4c1103524681], [0, 0, 1, 2, 3, 3, 4, 5, 6,
    6, 7, 8]⟩,
   ⟨8, 0o121442210334111230141431310334444430114411310442144140321344430, 0, 1, 4, 3,
    [0x4b1307158643, 0x4a1106154783, 0x4c0110457683], [0, 1, 2]⟩,
   ⟨8, 0o343344330411134440411333140234431120342411330134334410134342310, 0, 1, 3, 2,
    [0x4d0556842170, 0x4e1678215046], [0, 1]⟩,
   ⟨8, 0o221413220434133240324341330334444230134114310433334340123444310, 0, 1, 4, 2,
    [0x4f1200123874, 0x411515874062, 0x421780541726, 0x431370458126], [0, 0, 0, 0, 0, 1, 2, 3]⟩,
   ⟨8, 0o333344130241133320221313420413431240433411140334333330413143340, 0, 1, 3, 4,
    [0x500561824307, 0x511321438607, 0x521151260487], [0, 1, 0, 1, 2]⟩]

/-- The networks of the lemmas of part 1878 are well formed and occur in no representation. -/
theorem dead1878 : ∀ p ∈ lemmas1878.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas41.map (fun l => (l.n, l.code)),
       lemmas84.map (fun l => (l.n, l.code)),
       lemmas124.map (fun l => (l.n, l.code)),
       lemmas134.map (fun l => (l.n, l.code)),
       lemmas205.map (fun l => (l.n, l.code)),
       lemmas321.map (fun l => (l.n, l.code)),
       lemmas322.map (fun l => (l.n, l.code)),
       lemmas372.map (fun l => (l.n, l.code)),
       lemmas482.map (fun l => (l.n, l.code)),
       lemmas573.map (fun l => (l.n, l.code)),
       lemmas580.map (fun l => (l.n, l.code)),
       lemmas581.map (fun l => (l.n, l.code)),
       lemmas595.map (fun l => (l.n, l.code)),
       lemmas629.map (fun l => (l.n, l.code)),
       lemmas669.map (fun l => (l.n, l.code)),
       lemmas676.map (fun l => (l.n, l.code)),
       lemmas683.map (fun l => (l.n, l.code)),
       lemmas749.map (fun l => (l.n, l.code)),
       lemmas822.map (fun l => (l.n, l.code)),
       lemmas836.map (fun l => (l.n, l.code)),
       lemmas1000.map (fun l => (l.n, l.code)),
       lemmas1077.map (fun l => (l.n, l.code)),
       lemmas1091.map (fun l => (l.n, l.code)),
       lemmas1095.map (fun l => (l.n, l.code)),
       lemmas1116.map (fun l => (l.n, l.code)),
       lemmas1170.map (fun l => (l.n, l.code)),
       lemmas1202.map (fun l => (l.n, l.code)),
       lemmas1215.map (fun l => (l.n, l.code)),
       lemmas1223.map (fun l => (l.n, l.code)),
       lemmas1238.map (fun l => (l.n, l.code)),
       lemmas1328.map (fun l => (l.n, l.code)),
       lemmas1343.map (fun l => (l.n, l.code)),
       lemmas1353.map (fun l => (l.n, l.code)),
       lemmas1379.map (fun l => (l.n, l.code)),
       lemmas1385.map (fun l => (l.n, l.code)),
       lemmas1387.map (fun l => (l.n, l.code)),
       lemmas1465.map (fun l => (l.n, l.code)),
       lemmas1489.map (fun l => (l.n, l.code)),
       lemmas1492.map (fun l => (l.n, l.code)),
       lemmas1506.map (fun l => (l.n, l.code)),
       lemmas1507.map (fun l => (l.n, l.code)),
       lemmas1526.map (fun l => (l.n, l.code)),
       lemmas1537.map (fun l => (l.n, l.code)),
       lemmas1562.map (fun l => (l.n, l.code)),
       lemmas1568.map (fun l => (l.n, l.code)),
       lemmas1590.map (fun l => (l.n, l.code)),
       lemmas1596.map (fun l => (l.n, l.code)),
       lemmas1599.map (fun l => (l.n, l.code)),
       lemmas1637.map (fun l => (l.n, l.code)),
       lemmas1638.map (fun l => (l.n, l.code)),
       lemmas1712.map (fun l => (l.n, l.code)),
       lemmas1724.map (fun l => (l.n, l.code)),
       lemmas1742.map (fun l => (l.n, l.code)),
       lemmas1757.map (fun l => (l.n, l.code)),
       lemmas1780.map (fun l => (l.n, l.code)),
       lemmas1835.map (fun l => (l.n, l.code)),
       lemmas1848.map (fun l => (l.n, l.code)),
       lemmas1859.map (fun l => (l.n, l.code)),
       lemmas1863.map (fun l => (l.n, l.code)),
       lemmas1866.map (fun l => (l.n, l.code)),
       lemmas1867.map (fun l => (l.n, l.code)),
       lemmas1868.map (fun l => (l.n, l.code)),
       lemmas1869.map (fun l => (l.n, l.code)),
       lemmas1870.map (fun l => (l.n, l.code)),
       lemmas1871.map (fun l => (l.n, l.code)),
       lemmas1872.map (fun l => (l.n, l.code))])
    (refs :=
      [(36, 6), (2, 31), (23, 8), (4, 5), (1, 22), (31, 12), (23, 9), (3, 22), (46, 10), (55, 27),
       (65, 9), (6, 10), (43, 1), (14, 27), (53, 29), (30, 22), (59, 1), (65, 11), (42, 11),
       (61, 0), (24, 29), (63, 12), (18, 25), (18, 26), (49, 19), (48, 29), (39, 6), (0, 21),
       (15, 6), (15, 7), (31, 14), (65, 17), (22, 11), (21, 11), (25, 12), (54, 13), (10, 17),
       (9, 28), (11, 22), (65, 20), (34, 27), (27, 15), (45, 24), (17, 4), (64, 11), (57, 1),
       (5, 30), (41, 29), (28, 1), (12, 4), (12, 5), (45, 25), (60, 28), (33, 0), (55, 10),
       (45, 26), (29, 10), (40, 15), (51, 0), (62, 7), (62, 25), (44, 4), (13, 3), (8, 11),
       (32, 1), (58, 12), (63, 31), (56, 11), (38, 22), (20, 11), (16, 2), (19, 6), (47, 9),
       (7, 9), (65, 29), (35, 26), (61, 16), (26, 11), (62, 17), (50, 27), (37, 16), (52, 2),
       (65, 23)])
    (imports :=
      [(8, 0o414333440213132120314344130134133110243314320133334410142413310),
       (8, 0o131243410434143340423111340143124210134413410433413340443114340),
       (8, 0o133413410312443330414143140334342130142144310313414430143432110),
       (8, 0o133414110341243330411343440321341130334121230434431340113434310),
       (8, 0o341144330414131440332141130423414340143412210344313430431443440),
       (8, 0o314433230434113140433444340113244310431313140433143340123421310),
       (8, 0o311214230441343140214341420341421130443134440314431430123443110),
       (8, 0o321122430314213230413341140413314140133223110412133340443433140),
       (8, 0o144133410412343440313314130444312140123333410143434210143133410),
       (8, 0o133242110441342340113343410343421130443433440132433410112443310),
       (8, 0o313434430321444130331443230421141340433341240134441310244413320),
       (8, 0o331412330143434310144341410324343430341144230422334440134431210),
       (8, 0o332313430434143340122132310343134230411112440333413130443311340),
       (8, 0o421133440233411220131341310433413340143341310433133440341443330),
       (8, 0o414331440413343140331244130142333310434331440411422340143434110),
       (8, 0o312441330331124130434242340121341310324414230131221210434434340),
       (8, 0o131344410334433330211441320112434110344441130134342410243444320),
       (8, 0o441123240343141430314441430413313140433214140333443330221433320),
       (8, 0o444331340131434410344134330431131440144344310111311410334314130),
       (8, 0o331443430141444310441131440313141430143441110333413430144313310),
       (8, 0o413143140443113140144333410414313440334414130443134340113334410),
       (8, 0o422122240411214240134312110334411330144224310342134430324144430),
       (8, 0o214133420114124110324344130331114230112314310433231140444412340),
       (8, 0o131433410441242340334111430212141320143324110433412440442113340),
       (8, 0o441344240314232430431121140313234330142421110244313420122222410),
       (8, 0o444314240133412410241244320413233440342141130324123430122422210),
       (8, 0o122233110334144230441312340123424410133311210243433320114143410),
       (8, 0o433241440441331340121433410143421210142431410431343440441342340),
       (8, 0o413343140231143120311233330431431140343411330343421430313343430),
       (8, 0o211242420113434110443341140344323430441443440132334410444431340),
       (8, 0o343411430411243440434313140413441340343124130421433440443143240),
       (8, 0o331142130414333340333141130443314340133433410412313340413433140),
       (8, 0o133414310313344330441313140311443430133131110434431340134143310),
       (8, 0o413423340311234130343433130324441430133223210123344310134343210),
       (8, 0o142314410331431430143132310134431410133143310414314340141343110),
       (8, 0o431141340421133340114141210433311140344414330411313440233434120),
       (8, 0o341114430313144430314131130343213130443114440314413430144323110),
       (8, 0o431143340421133340114141210433311140344414330413313440233434120),
       (8, 0o341113330431441440141331310431411440443141340243431420131343410),
       (8, 0o414341340113313110424344140434333240411434340311134130433431140),
       (8, 0o411343340313114130444331140123333410341414230313133430434331140),
       (8, 0o434413340331443330144144310114441410343144130313414430133443110),
       (8, 0o313444130144134110343143430114344410313413130344314130414433440),
       (8, 0o413334440314131130143443110124434410113313210444344140341443430),
       (8, 0o413141340441331140323443430114411210344433130441344440331444430),
       (8, 0o341334430144131410144331410343434430144314410434333440141344310),
       (8, 0o343411330141334410132433410314141330134132110431344340334314330),
       (8, 0o334314430142344310414134440133132110144134310444413440344314430),
       (8, 0o341314430141433410443331440134131410143143310414334440143313110),
       (8, 0o333414130143213310141423410143443410134121410424143340113244210),
       (8, 0o314331430414143140122244110344334230131312410241424320143431410),
       (8, 0o344121330341142430144334410313411430343214130411433440132343110),
       (8, 0o133114410443213340144333410314413430244124120114134410243344120),
       (8, 0o433211440414231340134433110134424310112124310331344130141342310),
       (8, 0o343341430112434410333413130414432340411443140121344110344141230),
       (8, 0o431144340133324310341341330421413440433431240314231330134443110),
       (8, 0o414133340114334110432124140313414330341332130443313440134241410),
       (8, 0o143441310433144440412333340114443110334412130211434320134344110),
       (8, 0o313324430314234130413433140413334140143223110124343410144333210),
       (8, 0o334234130141433310334144430213321320121344110334313230413431340),
       (8, 0o141343410333144430413431340413333140144413110313443430144334110),
       (8, 0o334341130434311340414334340413334140314434130141133110211334420),
       (8, 0o413313440413213140432143140114333310214122120323114130343434230),
       (8, 0o341113330334144430114341310334414130433114340433434340134443310),
       (8, 0o114434310331344130414334340313441130123334110444433240134343410),
       (8, 0o424314340124333210213134220122134110344133230444312440133314410),
       (8, 0o321223130331244230442331340314421430434222140123434310114344210),
       (8, 0o212241220333144130413442340443323140231413420341443330124431410),
       (7, 0o324134030114430210213204120133014110240343320104323410),
       (8, 0o413241340342313130332343430214122320113432110241134120133413410),
       (8, 0o243431320212113420131413110443442340313311430421143140133143210),
       (8, 0o411433240113314110234341120212443320144334110433132440124444310),
       (8, 0o124134310143413210221234420313313230142341110344123430133332410),
       (8, 0o344111330431242440131344310423311340243121220231433420132433310),
       (8, 0o144323310144133410332414430123334310144212210133343410233134320),
       (8, 0o244313320222113420341314230341332430312111430433131140433132340),
       (8, 0o344213130432144440113334310234422120124113310443434240214344420),
       (8, 0o414134340311334130122134110343411230143332410414313440334343130),
       (8, 0o233344420221414320114413210413431140433444140334143330144143310),
       (7, 0o143323010342430430131403410134032310210241320103344110),
       (8, 0o341413330433344440411311340143443110443131440333433430134143310),
       (8, 0o413314340443433140313343430114433110344143130444334440133444410),
       (8, 0o412121440443433140141332410433413440341241330441333440143341410)])
    (CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead84 <|
      CycleCode.dead_cons dead124 <|
      CycleCode.dead_cons dead134 <|
      CycleCode.dead_cons dead205 <|
      CycleCode.dead_cons dead321 <|
      CycleCode.dead_cons dead322 <|
      CycleCode.dead_cons dead372 <|
      CycleCode.dead_cons dead482 <|
      CycleCode.dead_cons dead573 <|
      CycleCode.dead_cons dead580 <|
      CycleCode.dead_cons dead581 <|
      CycleCode.dead_cons dead595 <|
      CycleCode.dead_cons dead629 <|
      CycleCode.dead_cons dead669 <|
      CycleCode.dead_cons dead676 <|
      CycleCode.dead_cons dead683 <|
      CycleCode.dead_cons dead749 <|
      CycleCode.dead_cons dead822 <|
      CycleCode.dead_cons dead836 <|
      CycleCode.dead_cons dead1000 <|
      CycleCode.dead_cons dead1077 <|
      CycleCode.dead_cons dead1091 <|
      CycleCode.dead_cons dead1095 <|
      CycleCode.dead_cons dead1116 <|
      CycleCode.dead_cons dead1170 <|
      CycleCode.dead_cons dead1202 <|
      CycleCode.dead_cons dead1215 <|
      CycleCode.dead_cons dead1223 <|
      CycleCode.dead_cons dead1238 <|
      CycleCode.dead_cons dead1328 <|
      CycleCode.dead_cons dead1343 <|
      CycleCode.dead_cons dead1353 <|
      CycleCode.dead_cons dead1379 <|
      CycleCode.dead_cons dead1385 <|
      CycleCode.dead_cons dead1387 <|
      CycleCode.dead_cons dead1465 <|
      CycleCode.dead_cons dead1489 <|
      CycleCode.dead_cons dead1492 <|
      CycleCode.dead_cons dead1506 <|
      CycleCode.dead_cons dead1507 <|
      CycleCode.dead_cons dead1526 <|
      CycleCode.dead_cons dead1537 <|
      CycleCode.dead_cons dead1562 <|
      CycleCode.dead_cons dead1568 <|
      CycleCode.dead_cons dead1590 <|
      CycleCode.dead_cons dead1596 <|
      CycleCode.dead_cons dead1599 <|
      CycleCode.dead_cons dead1637 <|
      CycleCode.dead_cons dead1638 <|
      CycleCode.dead_cons dead1712 <|
      CycleCode.dead_cons dead1724 <|
      CycleCode.dead_cons dead1742 <|
      CycleCode.dead_cons dead1757 <|
      CycleCode.dead_cons dead1780 <|
      CycleCode.dead_cons dead1835 <|
      CycleCode.dead_cons dead1848 <|
      CycleCode.dead_cons dead1859 <|
      CycleCode.dead_cons dead1863 <|
      CycleCode.dead_cons dead1866 <|
      CycleCode.dead_cons dead1867 <|
      CycleCode.dead_cons dead1868 <|
      CycleCode.dead_cons dead1869 <|
      CycleCode.dead_cons dead1870 <|
      CycleCode.dead_cons dead1871 <|
      CycleCode.dead_cons dead1872 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
