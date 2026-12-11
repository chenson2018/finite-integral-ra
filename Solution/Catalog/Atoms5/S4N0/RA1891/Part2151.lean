/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part59
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part510
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part513
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part571
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part583
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part694
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part696
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1151
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1211
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1370
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1380
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1393
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1406
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1762
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1934
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1966
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2079
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2085
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2087
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2088
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2095
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2107
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2130
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2146
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2148
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2151
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2151. -/
def lemmas2151 : List CycleCode.ChunkLemma :=
  [⟨8, 0o114334410331414130434444340113131310433344140334143330244413320, 0, 1, 3, 2,
    [0x00160457281, 0x11678524316, 0x21783752641, 0x31026410758, 0x41017546028, 0x50046271508,
    0x60106154782], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o114343310334413130241144320134434410141441310443114440233441420, 0, 1, 4, 2,
    [0x71304638275, 0x80234025876, 0x91063170248, 0xa1102347681, 0xb1564823075, 0xc1010467328],
    [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o334144130131114310324334330212411220232414120334132330114342310, 0, 1, 3, 4,
    [0xd1246725803, 0xe0412485670, 0xf1514865207, 0x100001527648, 0x111302148673, 0x120374658203,
    0x130004216758], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o143424410414213440331313130124444310223221220424134240143143210, 0, 1, 4, 3,
    [0x101001745638, 0x141503816452, 0x151375468320, 0xe1414387650, 0xf0513867405, 0x161335768402,
    0x131003416578], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o311443430411313140431341140344241330143431410323134430143423210, 0, 1, 3, 3,
    [0x170153017682, 0x181003016578], [0, 1]⟩,
   ⟨8, 0o431334140134332310441321340321234430112331210434331140112222310, 0, 1, 4, 2,
    [0x190648613750, 0x1a1784173650, 0x1b0173451086, 0x1c0105471386, 0x1d1051364278,
    0x1e1054631278, 0x1f1658762431, 0x200313728465, 0x210312438765, 0x221407486513], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 2, 9]⟩,
   ⟨8, 0o144343310434231440331314330114434310444421140333334430231144320, 0, 1, 2, 4,
    [0x230563847051, 0x211302658734], [0, 1, 0]⟩,
   ⟨8, 0o343144130313441430441333140234413420144441310334434430211344320, 0, 1, 2, 4,
    [0x240785426710, 0x250376438052, 0x260576830452, 0x271638640752], [0, 1, 2, 0, 3]⟩]

/-- The networks of the lemmas of part 2151 are well formed and occur in no representation. -/
theorem dead2151 : ∀ p ∈ lemmas2151.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas59.map (fun l => (l.n, l.code)),
       lemmas510.map (fun l => (l.n, l.code)),
       lemmas513.map (fun l => (l.n, l.code)),
       lemmas571.map (fun l => (l.n, l.code)),
       lemmas583.map (fun l => (l.n, l.code)),
       lemmas694.map (fun l => (l.n, l.code)),
       lemmas696.map (fun l => (l.n, l.code)),
       lemmas1151.map (fun l => (l.n, l.code)),
       lemmas1201.map (fun l => (l.n, l.code)),
       lemmas1211.map (fun l => (l.n, l.code)),
       lemmas1370.map (fun l => (l.n, l.code)),
       lemmas1380.map (fun l => (l.n, l.code)),
       lemmas1393.map (fun l => (l.n, l.code)),
       lemmas1406.map (fun l => (l.n, l.code)),
       lemmas1503.map (fun l => (l.n, l.code)),
       lemmas1576.map (fun l => (l.n, l.code)),
       lemmas1762.map (fun l => (l.n, l.code)),
       lemmas1934.map (fun l => (l.n, l.code)),
       lemmas1966.map (fun l => (l.n, l.code)),
       lemmas2079.map (fun l => (l.n, l.code)),
       lemmas2085.map (fun l => (l.n, l.code)),
       lemmas2087.map (fun l => (l.n, l.code)),
       lemmas2088.map (fun l => (l.n, l.code)),
       lemmas2095.map (fun l => (l.n, l.code)),
       lemmas2107.map (fun l => (l.n, l.code)),
       lemmas2130.map (fun l => (l.n, l.code)),
       lemmas2146.map (fun l => (l.n, l.code)),
       lemmas2148.map (fun l => (l.n, l.code))])
    (refs :=
      [(26, 30), (12, 31), (9, 28), (0, 6), (19, 4), (9, 25), (18, 2), (10, 7), (27, 12), (13, 0),
       (16, 16), (2, 5), (17, 27), (23, 3), (11, 27), (25, 15), (27, 14), (7, 26), (24, 9),
       (4, 9), (1, 9), (22, 14), (22, 15), (26, 15), (19, 16), (21, 19), (21, 20), (15, 30),
       (15, 31), (5, 13), (3, 30), (8, 15), (27, 22), (27, 23), (5, 14), (6, 19), (14, 16),
       (27, 24), (20, 6), (27, 25)])
    (imports :=
      [(8, 0o433143140144332310441233440141414410344431430133321410212344320),
       (8, 0o114343110312124130334344130134332310144414310413234440114434110),
       (8, 0o133142210443114340141333410343313430314411430412133140424334140),
       (8, 0o314443130413143140413344140233243120334413330133433310113424310),
       (8, 0o334124230131341310343334330411411440333233130444431340121343410),
       (8, 0o314341330411344140334314130414431340422434140441434240334142430),
       (8, 0o424143340133144210434234340414413340431414140133424310234341320),
       (8, 0o341334330411432440313141130214331120142343110314314430132432110),
       (8, 0o111443410432143140444331340114442410213414120313434130143343110),
       (8, 0o311434430341113130423321440433141240333313330414133340143213110),
       (8, 0o313443230143313110143333410341343430144433410413131440223334120),
       (8, 0o413341440141332110133443410133131310143433310431343440142413310),
       (8, 0o231433220344133330431421440133444310431311340133343310123241310),
       (8, 0o431433240411431340342111130314241430142342110413314440221122120),
       (8, 0o324314130114143210433444140143334310133113410344443330113433410),
       (8, 0o231441320344133330331441430113444310344411130431343440133444310),
       (8, 0o133144310334124330431313340411414340342411130334231430134142310),
       (8, 0o413431240413132140231343120143243310341311430411333440122421110),
       (8, 0o433241140334142330131413310143224310431411440321443330212121220),
       (8, 0o431413340123434310314441230143443110314144430333343130134444310),
       (8, 0o431431240123142310444311240134343410132314310421434340122132210),
       (8, 0o341132330432411440111231310332412130413341340242122120231343420),
       (8, 0o433414240332411330114323310314242130431144140324134330221221220),
       (8, 0o343144130344141430143323410313314430314413130134433110111234310),
       (7, 0o431433040143340310144401410342043430130334410103442310),
       (8, 0o131314210122224310344121230143132410342124430314213430224212120),
       (8, 0o122222310114432210314412130434124140332244330122344310232112220),
       (8, 0o313411430341224130412233440322141130123122210421222240144313210),
       (8, 0o221124220433421240113231310432413140123243310244222220121343410),
       (8, 0o431314240141332310341421430443231440212131420414343140122222110),
       (8, 0o313414230441212140344323430114241410332124130414134340222222120),
       (8, 0o241133420111332410341431130443411440213331420413343140142343110),
       (8, 0o144213310311344430311434130423121140212131220343443130134312410),
       (8, 0o411243340214331120341341130134424410112431310433334140131442310),
       (8, 0o123221210113434210343143130122323410143243210431312440124433310),
       (8, 0o433114340113434310212343120443413140343142430124333410334443230),
       (8, 0o123134210413433240313443130443313140341343430414343440223431120),
       (8, 0o331114430133134310214431320244113120213114420334344130144313310),
       (8, 0o311134430131134110222131320424111240433312240434314340144313310),
       (8, 0o242313120422114440114432210343432130144114410333143430114344310)])
    (CycleCode.dead_cons dead59 <|
      CycleCode.dead_cons dead510 <|
      CycleCode.dead_cons dead513 <|
      CycleCode.dead_cons dead571 <|
      CycleCode.dead_cons dead583 <|
      CycleCode.dead_cons dead694 <|
      CycleCode.dead_cons dead696 <|
      CycleCode.dead_cons dead1151 <|
      CycleCode.dead_cons dead1201 <|
      CycleCode.dead_cons dead1211 <|
      CycleCode.dead_cons dead1370 <|
      CycleCode.dead_cons dead1380 <|
      CycleCode.dead_cons dead1393 <|
      CycleCode.dead_cons dead1406 <|
      CycleCode.dead_cons dead1503 <|
      CycleCode.dead_cons dead1576 <|
      CycleCode.dead_cons dead1762 <|
      CycleCode.dead_cons dead1934 <|
      CycleCode.dead_cons dead1966 <|
      CycleCode.dead_cons dead2079 <|
      CycleCode.dead_cons dead2085 <|
      CycleCode.dead_cons dead2087 <|
      CycleCode.dead_cons dead2088 <|
      CycleCode.dead_cons dead2095 <|
      CycleCode.dead_cons dead2107 <|
      CycleCode.dead_cons dead2130 <|
      CycleCode.dead_cons dead2146 <|
      CycleCode.dead_cons dead2148 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
