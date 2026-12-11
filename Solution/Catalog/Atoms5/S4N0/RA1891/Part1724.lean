/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part120
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part158
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part278
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part286
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part306
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part335
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part395
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part411
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part499
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part516
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part930
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1028
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1143
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1183
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1250
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1269
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1408
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1483
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1561
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1609
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1611
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1649
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1652
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1683
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1685
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1686
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1693
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1694
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1699
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1700
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1703
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1706
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1707
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1724
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1724. -/
def lemmas1724 : List CycleCode.ChunkLemma :=
  [⟨8, 0o313324430314234130413433140413334140143223110124343410144333210, 0, 1, 4, 2,
    [0x01351708364, 0x11275013864, 0x21668450712, 0x31534861057], [0, 1, 2, 3, 0]⟩,
   ⟨8, 0o441134340331134430124231310334411230243314320414324440134343110, 0, 1, 4, 2,
    [0x41784723610, 0x51782367401, 0x60786243710, 0x71214376802], [0, 1, 2, 1, 3]⟩,
   ⟨8, 0o113423210413314140434433140132343310144234310343142430124334410, 0, 1, 3, 3,
    [0x80434286510, 0x91323568401, 0xa0628635410, 0xb0335628410, 0xc1786245301, 0xd1343568201,
    0xe0253462810, 0xf0452384601, 0x101210654823, 0x110137526180], [0, 1, 2, 2, 3, 4, 5, 6, 7, 7,
    8, 9]⟩,
   ⟨8, 0o343141330143424410433243440432213340124443310211222220434424140, 0, 1, 3, 3,
    [0x120276153802, 0x130452684017], [0, 0, 1]⟩,
   ⟨8, 0o211241220344134130433441440133124310133413310441343340124413410, 0, 1, 3, 4,
    [0x141104351286, 0x150042150368, 0x161618360527, 0x170140316285, 0x180203154826], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o112334310314313130444322140134234410134334310414134340133224110, 0, 1, 3, 3,
    [0x191170526184, 0x1a0030217658, 0x1b1021607548, 0x1c0012567048], [0, 1, 2, 3]⟩,
   ⟨8, 0o311441330421144140234231220214241320321414130231424220134321310, 0, 1, 4, 3,
    [0x1d1003126758, 0x1e0161572083, 0x1f0401387625, 0x200123067185, 0x210300718652,
    0x221016207538], [0, 1, 2, 3, 4, 5, 2]⟩,
   ⟨8, 0o143324410144114410434313440133334310341214330424133440144131210, 0, 1, 3, 2,
    [0x230063102548, 0x240162530184, 0x251153602184, 0x261030265148, 0x270021035648,
    0x280012650348, 0x291163145087, 0x2a0565824103, 0x2b0251264803, 0x2c0112560384,
    0x2d0135142786, 0x2e1005361248, 0x2d0141532786, 0x2f0121653084], [0, 1, 2, 3, 4, 5, 6, 7, 7,
    8, 8, 9, 10, 11, 12, 13, 6]⟩,
   ⟨8, 0o311444430314443130331341130134444310223441320314434230143443110, 0, 1, 2, 4,
    [0x300787251046], [0]⟩,
   ⟨8, 0o141413310443334440111431410333343130241131320143343410134331410, 0, 1, 2, 3,
    [0x301784351076], [0]⟩,
   ⟨8, 0o143133310414143440313343130424114140133313210243434320133413410, 0, 1, 2, 3,
    [0x301787461035], [0]⟩]

/-- The networks of the lemmas of part 1724 are well formed and occur in no representation. -/
theorem dead1724 : ∀ p ∈ lemmas1724.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code)),
       lemmas120.map (fun l => (l.n, l.code)),
       lemmas158.map (fun l => (l.n, l.code)),
       lemmas278.map (fun l => (l.n, l.code)),
       lemmas286.map (fun l => (l.n, l.code)),
       lemmas306.map (fun l => (l.n, l.code)),
       lemmas335.map (fun l => (l.n, l.code)),
       lemmas395.map (fun l => (l.n, l.code)),
       lemmas411.map (fun l => (l.n, l.code)),
       lemmas437.map (fun l => (l.n, l.code)),
       lemmas499.map (fun l => (l.n, l.code)),
       lemmas516.map (fun l => (l.n, l.code)),
       lemmas519.map (fun l => (l.n, l.code)),
       lemmas930.map (fun l => (l.n, l.code)),
       lemmas1028.map (fun l => (l.n, l.code)),
       lemmas1143.map (fun l => (l.n, l.code)),
       lemmas1183.map (fun l => (l.n, l.code)),
       lemmas1250.map (fun l => (l.n, l.code)),
       lemmas1269.map (fun l => (l.n, l.code)),
       lemmas1408.map (fun l => (l.n, l.code)),
       lemmas1483.map (fun l => (l.n, l.code)),
       lemmas1561.map (fun l => (l.n, l.code)),
       lemmas1609.map (fun l => (l.n, l.code)),
       lemmas1611.map (fun l => (l.n, l.code)),
       lemmas1649.map (fun l => (l.n, l.code)),
       lemmas1652.map (fun l => (l.n, l.code)),
       lemmas1683.map (fun l => (l.n, l.code)),
       lemmas1685.map (fun l => (l.n, l.code)),
       lemmas1686.map (fun l => (l.n, l.code)),
       lemmas1693.map (fun l => (l.n, l.code)),
       lemmas1694.map (fun l => (l.n, l.code)),
       lemmas1699.map (fun l => (l.n, l.code)),
       lemmas1700.map (fun l => (l.n, l.code)),
       lemmas1703.map (fun l => (l.n, l.code)),
       lemmas1706.map (fun l => (l.n, l.code)),
       lemmas1707.map (fun l => (l.n, l.code))])
    (refs :=
      [(34, 23), (21, 11), (15, 24), (2, 28), (30, 23), (30, 24), (30, 26), (10, 0), (6, 13),
       (8, 25), (0, 19), (3, 11), (6, 14), (4, 18), (1, 19), (0, 20), (31, 12), (7, 29), (29, 9),
       (18, 6), (33, 28), (26, 3), (24, 17), (20, 15), (5, 7), (13, 15), (34, 29), (13, 19),
       (13, 20), (16, 29), (19, 28), (17, 30), (32, 6), (14, 30), (19, 29), (25, 2), (29, 10),
       (27, 31), (29, 21), (11, 28), (28, 0), (12, 12), (22, 22), (9, 26), (28, 1), (23, 4),
       (28, 8), (28, 2), (35, 7)])
    (imports :=
      [(8, 0o314314330312344130314444130343432130314134430334443130134444310),
       (8, 0o133414410431343340143343310324441430333133230444434340143443410),
       (8, 0o114344210433123140344414330413433440312414130324243130123142210),
       (8, 0o313341430414434140123323110434434240133443310431334340144243310),
       (8, 0o131122310144433310413341440213114120134243110432333340133414310),
       (8, 0o112323210214413120114432110343434130143244410333143430123343310),
       (8, 0o312142430131434110323412330314411230143443110432344440144143310),
       (8, 0o333421330414134340111423110334444130231211320331344330134241310),
       (8, 0o114334410311423130134344110313331330414344140434233140143434310),
       (8, 0o134143410443133340313434430313113130144413110423343440143314210),
       (8, 0o131433410344133330341141430314444430443311140233314420143443310),
       (8, 0o331414430441443340311141430133441110233141320234413320143443310),
       (8, 0o412134440413431140431342140314213330443341140334334430141423310),
       (8, 0o131244210443133340313431430343123130144413410344343430123314410),
       (8, 0o344444330131444410132234310311441330134442110334421330134344310),
       (8, 0o434443440113343310413444140233343120132433310413443340143432110),
       (8, 0o113244310344433130314443430313424130141444110334343430133441310),
       (8, 0o431344440121322310444131240334431430144434310314214430342344130),
       (8, 0o314143430213144120223424120334313230141413310323444430144231210),
       (8, 0o311442430433124140344231330133443410223414320432223240144343310),
       (8, 0o143134310134413410441333340341414430334341430114131310433344140),
       (8, 0o334114330434111340413344340433114140343113330444133440331413430),
       (8, 0o344133130344112430344124430341214430332314430413111340312222130),
       (8, 0o113434410314434130341133130344444430113341410334314130144343310),
       (8, 0o314134430331114130434434340413311340434314140334143330144334310),
       (8, 0o414133240214142120344134130431414440121314310433411240122341310),
       (8, 0o413344440113323110433413140413333340111433110324243130243131220),
       (8, 0o341434130113434410414121140422443140123344210324312230114243210),
       (8, 0o431414340433133340312411330131243110324112330234341220133124310),
       (8, 0o114344310241341120231244420133431310434431340134423310131444310),
       (8, 0o443143140212132420143333110434412440333413330413334340112343110),
       (8, 0o114343310231422120241334320413131440341441130143233410432311440),
       (8, 0o331423430114223310431431140343444330141221410323243430143341210),
       (7, 0o314433030143140110342204430133043410410312340403423140),
       (8, 0o321122430134314210433441340441314340133233410442141340244433420),
       (8, 0o414114440413311140143324110213313420431133140414133340241231120),
       (8, 0o114414410432413140313244330141142110133143410234121320243413320),
       (8, 0o411341340314321130311331130214434120314431130241234120131344410),
       (8, 0o143431210231144420133413310113341310432313140421443340124132210),
       (8, 0o423413140143132210114333410341243130143114410443331440112323410),
       (8, 0o413143240142331110144443410134112410133434310123344310221413220),
       (8, 0o313133130314124130441233140342414430123311410433222240114343310),
       (8, 0o131414410144313310112341410342344130331132430144132310143431410),
       (8, 0o341431330413214440131231110434443340131321310341124330134341410),
       (8, 0o431142340412323340113141110444412140133433410112214310233443120),
       (8, 0o341331430344421430344211430332434430221344320111222210441141140),
       (8, 0o113124410414331140334123130113314310342234130424313440141232210),
       (8, 0o414322340134123110144444310311434430121214110332241230233441320),
       (8, 0o241421220414413440131341110343344330144241410431133440123434310)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead120 <|
      CycleCode.dead_cons dead158 <|
      CycleCode.dead_cons dead278 <|
      CycleCode.dead_cons dead286 <|
      CycleCode.dead_cons dead306 <|
      CycleCode.dead_cons dead335 <|
      CycleCode.dead_cons dead395 <|
      CycleCode.dead_cons dead411 <|
      CycleCode.dead_cons dead437 <|
      CycleCode.dead_cons dead499 <|
      CycleCode.dead_cons dead516 <|
      CycleCode.dead_cons dead519 <|
      CycleCode.dead_cons dead930 <|
      CycleCode.dead_cons dead1028 <|
      CycleCode.dead_cons dead1143 <|
      CycleCode.dead_cons dead1183 <|
      CycleCode.dead_cons dead1250 <|
      CycleCode.dead_cons dead1269 <|
      CycleCode.dead_cons dead1408 <|
      CycleCode.dead_cons dead1483 <|
      CycleCode.dead_cons dead1561 <|
      CycleCode.dead_cons dead1609 <|
      CycleCode.dead_cons dead1611 <|
      CycleCode.dead_cons dead1649 <|
      CycleCode.dead_cons dead1652 <|
      CycleCode.dead_cons dead1683 <|
      CycleCode.dead_cons dead1685 <|
      CycleCode.dead_cons dead1686 <|
      CycleCode.dead_cons dead1693 <|
      CycleCode.dead_cons dead1694 <|
      CycleCode.dead_cons dead1699 <|
      CycleCode.dead_cons dead1700 <|
      CycleCode.dead_cons dead1703 <|
      CycleCode.dead_cons dead1706 <|
      CycleCode.dead_cons dead1707 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
