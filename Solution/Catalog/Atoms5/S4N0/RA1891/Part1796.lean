/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part48
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part69
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part71
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part90
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part116
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part143
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1009
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1023
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1044
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1320
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1444
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1453
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1554
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1596
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1617
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1639
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1641
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1679
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1689
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1702
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1727
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1734
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1736
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1756
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1763
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1771
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1774
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1775
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1777
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1782
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1783
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1785
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1792
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1793
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1795
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1796
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1796. -/
def lemmas1796 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413134140141423110423143440414311240214343120444214140113434410, 0, 1, 3, 3,
    [0x00425387401, 0x11026570418, 0x20347538210, 0x31782734510, 0x41114076582, 0x51608321574,
    0x60534817502, 0x70524830715, 0x81010547628, 0x90105624781, 0xa0064520718, 0xb1342378610,
    0xc1787305412, 0xd0117250684, 0xe1147035182], [0, 1, 2, 3, 4, 5, 3, 1, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 12, 8]⟩,
   ⟨8, 0o341423330324312430314131230433444140131234310133113310132341310, 0, 1, 4, 4,
    [0xf1401486573, 0x100461580347, 0x110150361487, 0x120235021874, 0x131150346187,
    0x141648710653, 0x150014036578, 0x160404786153, 0x171524837510, 0x180534857610,
    0x190057460318, 0x1a1783560147, 0x1b1364378510, 0x1c0043750618, 0x1d1553816047,
    0x1e0785174630, 0x1f0347318250, 0x201070536148, 0x211131507684, 0x221301528374,
    0x230781750463, 0x241010453678, 0x250526805347, 0x260434786105, 0x270473681054,
    0x280241730865, 0x290152301784, 0x2a1307438512, 0x2b1561834705, 0x2c1030176548,
    0x2d0367548310, 0x2e1363578410, 0x2f0447580123], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 16, 17, 18, 19, 20, 19, 21, 22, 23, 24, 25, 26, 26, 0, 2, 4, 6, 27, 27, 14,
    15, 28, 29, 17, 30, 31, 1, 32, 5, 7, 9, 11, 18]⟩,
   ⟨8, 0o143141310113434410341343130132413410343441330111332410434443140, 0, 1, 3, 3,
    [0x301608264371, 0x311431280746, 0x2d0780425637, 0x320006703428, 0x331648603721,
    0x2e1786405237, 0x341500867420, 0x351784260573, 0x361132701486], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨8, 0o114433310431311140133444310341441330133333410413141340231443120, 0, 1, 3, 2,
    [0x371030612458, 0x2d1012506748], [0, 1]⟩]

/-- The networks of the lemmas of part 1796 are well formed and occur in no representation. -/
theorem dead1796 : ∀ p ∈ lemmas1796.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas48.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas71.map (fun l => (l.n, l.code)),
       lemmas90.map (fun l => (l.n, l.code)),
       lemmas116.map (fun l => (l.n, l.code)),
       lemmas143.map (fun l => (l.n, l.code)),
       lemmas1009.map (fun l => (l.n, l.code)),
       lemmas1023.map (fun l => (l.n, l.code)),
       lemmas1044.map (fun l => (l.n, l.code)),
       lemmas1320.map (fun l => (l.n, l.code)),
       lemmas1444.map (fun l => (l.n, l.code)),
       lemmas1451.map (fun l => (l.n, l.code)),
       lemmas1453.map (fun l => (l.n, l.code)),
       lemmas1554.map (fun l => (l.n, l.code)),
       lemmas1596.map (fun l => (l.n, l.code)),
       lemmas1617.map (fun l => (l.n, l.code)),
       lemmas1639.map (fun l => (l.n, l.code)),
       lemmas1641.map (fun l => (l.n, l.code)),
       lemmas1656.map (fun l => (l.n, l.code)),
       lemmas1658.map (fun l => (l.n, l.code)),
       lemmas1679.map (fun l => (l.n, l.code)),
       lemmas1689.map (fun l => (l.n, l.code)),
       lemmas1702.map (fun l => (l.n, l.code)),
       lemmas1727.map (fun l => (l.n, l.code)),
       lemmas1734.map (fun l => (l.n, l.code)),
       lemmas1736.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1756.map (fun l => (l.n, l.code)),
       lemmas1763.map (fun l => (l.n, l.code)),
       lemmas1771.map (fun l => (l.n, l.code)),
       lemmas1774.map (fun l => (l.n, l.code)),
       lemmas1775.map (fun l => (l.n, l.code)),
       lemmas1777.map (fun l => (l.n, l.code)),
       lemmas1782.map (fun l => (l.n, l.code)),
       lemmas1783.map (fun l => (l.n, l.code)),
       lemmas1785.map (fun l => (l.n, l.code)),
       lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1792.map (fun l => (l.n, l.code)),
       lemmas1793.map (fun l => (l.n, l.code)),
       lemmas1795.map (fun l => (l.n, l.code))])
    (refs :=
      [(23, 16), (31, 1), (23, 17), (30, 0), (4, 9), (32, 29), (39, 0), (18, 25), (4, 10),
       (21, 23), (12, 20), (35, 19), (10, 17), (28, 29), (0, 3), (24, 20), (8, 16), (33, 6),
       (33, 7), (5, 4), (15, 2), (1, 24), (17, 26), (19, 22), (23, 21), (21, 10), (7, 20),
       (30, 16), (11, 17), (8, 17), (36, 16), (13, 16), (2, 8), (29, 23), (6, 22), (25, 7),
       (4, 17), (5, 27), (16, 9), (34, 15), (27, 6), (11, 24), (34, 16), (9, 15), (19, 23),
       (39, 1), (39, 2), (22, 26), (38, 5), (37, 7), (36, 21), (3, 13), (26, 3), (14, 18),
       (20, 5), (14, 29)])
    (imports :=
      [(8, 0o321314430211441220114411110443331140314144430344443130141134410),
       (8, 0o344313130134322410133144310143334310414133440333213130412434340),
       (8, 0o344414330114341410213144120321444130133133210444411340131443410),
       (8, 0o114344410421433140141314210321331430334441230134331310143134310),
       (8, 0o313214330443331140143433410314423430113133110444344140131343410),
       (8, 0o433131440414433340212133120344114130133342410131314310443313340),
       (8, 0o411124240143431110341341430411413440113241110434331140421443340),
       (8, 0o142434310143344410134332410411243340114334110414431140134324110),
       (8, 0o113323410341434130311433430431131140343241330323341430344313230),
       (8, 0o434313140134111310444224340134434410344114330443124440311244430),
       (8, 0o414342240413344140341134130434433440113431310442414140324343430),
       (8, 0o134133410243333320131134410333113330244331320243313420143314410),
       (8, 0o134314310111434310323124130341331230314143430314311130334234130),
       (8, 0o441123440311433430344411130414411440333244130143344310143143410),
       (8, 0o443331140111334410331433130213231320134331110431343340314324330),
       (8, 0o133244110431144340124133310114421210443414140314414430314343130),
       (8, 0o131242310141333310131341410431421340143431310442331440133443410),
       (8, 0o313131430121443110434343240124311310343344230111434410343433130),
       (8, 0o111334410341143130314341430112331110433314140414432340143433110),
       (8, 0o414414340132134110334434330241142320114114410344341130434314440),
       (8, 0o114324310333144130444334340111433410241214120434431440134341310),
       (8, 0o313113430442311140123343410414312240334133130433134340341434330),
       (8, 0o434213140112334310433444140443322340134133410133343310114434310),
       (8, 0o411231440131443110443331340314121430344343130141434410143314410),
       (8, 0o431443140331234330111441310431341140333421330123341310114433210),
       (8, 0o433311140133433310244333320241133420114144410331331130413314340),
       (8, 0o411334340131433110441431340212431420134341110444342340133344410),
       (8, 0o234141220314443330341414130134414410333441330141444310123143410),
       (8, 0o413423340411433140433333140331441330214243320113331110433344140),
       (8, 0o111444310343133130313141430114443110224413120344314230133444410),
       (8, 0o143124410143313410331313430134313310244231320424134440143134210),
       (8, 0o143133410433243440341113330411113440134321110433411340343114330),
       (8, 0o433441440412133340141433110343342430121411410431343240143331310),
       (8, 0o411333340114134110434141140423334340411314240123313110434431240),
       (8, 0o144314310113444410311344130112433110344141130334432430134444310),
       (8, 0o411432440311313130431341140333141330421331340242133220443411440),
       (8, 0o141414310341243430432141440143341310333122430414413340133433110),
       (8, 0o313413230123423110444333240314343430134144110443234340123334410),
       (8, 0o441431140112343410333341130144342310123333410111434210313433130),
       (8, 0o433334140413114340212323120443133140113312410344133130314213430),
       (8, 0o314412330331411130433344340114141310423143140432134240331413330),
       (8, 0o413144340131233110134143310134411310343424330314314430133443110),
       (8, 0o431341440134342310314441330414134140334434130131444310142414310),
       (8, 0o113242410344411130314343430331124130134444310432131340441414340),
       (8, 0o143313310142433410411433440431432140422141340443341240133342410),
       (8, 0o332141230414433340331132130143414310144441410311313430123344110),
       (8, 0o344321230131341410344144330314431430133234110431414340121443310),
       (8, 0o131433410443324340131411410444343340131331410133244310144131310),
       (8, 0o413344340114124110344313130141434410142414410134231410134142310),
       (8, 0o341411430143124410113431410424343140433113240411244340144333110),
       (7, 0o143144010313440430341303130131013410330441330204431320),
       (8, 0o413144240141224110341343430441311440143421410314231430124433110),
       (6, 0o311440030113300110434001140430043340100434310),
       (8, 0o143413310413441440311343130311443130344141130333431430131444310),
       (8, 0o414311440311433130414214140334331130244144320411324440143134110),
       (8, 0o414144140121334110144344210313211430342434130134333410114422310)])
    (CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead71 <|
      CycleCode.dead_cons dead90 <|
      CycleCode.dead_cons dead116 <|
      CycleCode.dead_cons dead143 <|
      CycleCode.dead_cons dead1009 <|
      CycleCode.dead_cons dead1023 <|
      CycleCode.dead_cons dead1044 <|
      CycleCode.dead_cons dead1320 <|
      CycleCode.dead_cons dead1444 <|
      CycleCode.dead_cons dead1451 <|
      CycleCode.dead_cons dead1453 <|
      CycleCode.dead_cons dead1554 <|
      CycleCode.dead_cons dead1596 <|
      CycleCode.dead_cons dead1617 <|
      CycleCode.dead_cons dead1639 <|
      CycleCode.dead_cons dead1641 <|
      CycleCode.dead_cons dead1656 <|
      CycleCode.dead_cons dead1658 <|
      CycleCode.dead_cons dead1679 <|
      CycleCode.dead_cons dead1689 <|
      CycleCode.dead_cons dead1702 <|
      CycleCode.dead_cons dead1727 <|
      CycleCode.dead_cons dead1734 <|
      CycleCode.dead_cons dead1736 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1756 <|
      CycleCode.dead_cons dead1763 <|
      CycleCode.dead_cons dead1771 <|
      CycleCode.dead_cons dead1774 <|
      CycleCode.dead_cons dead1775 <|
      CycleCode.dead_cons dead1777 <|
      CycleCode.dead_cons dead1782 <|
      CycleCode.dead_cons dead1783 <|
      CycleCode.dead_cons dead1785 <|
      CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1792 <|
      CycleCode.dead_cons dead1793 <|
      CycleCode.dead_cons dead1795 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
