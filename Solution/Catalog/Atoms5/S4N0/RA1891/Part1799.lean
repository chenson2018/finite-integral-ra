/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part62
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part65
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part109
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part124
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part141
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part142
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part161
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1090
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1312
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1659
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1711
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1769
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1779
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1781
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1785
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1786
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1790
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1792
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1793
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1798
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1799
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1799. -/
def lemmas1799 : List CycleCode.ChunkLemma :=
  [⟨8, 0o243134320114242410441143140311214430432321140414411340132422110, 0, 1, 3, 3,
    [0x01116742583, 0x11526871534, 0x21786243517, 0x31051742638, 0x40103157286, 0x50678165203],
    [0, 1, 2, 3, 4, 5, 5]⟩,
   ⟨8, 0o314334230331113130442344340111231410232312120324131330123422210, 0, 1, 4, 4,
    [0x10532851674, 0x20782347615, 0x00112543687, 0x61136150487], [0, 1, 2, 3]⟩,
   ⟨8, 0o342144330313131430141212110322313430324411230334322230131134310, 0, 1, 4, 4,
    [0x00104752683, 0x10524870635, 0x20784253607, 0x71067015238, 0x80137026581, 0x91420687531,
    0xa1175061283], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o143133110334144430134443310441414340133314410133441310214443320, 0, 1, 2, 4,
    [0xb1537862145, 0xc0530862745, 0xd0500876341, 0xe1062743158, 0xf1203716804, 0x101114763285],
    [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o214233120314331130242434120441324440133332410433341340111333310, 0, 1, 2, 4,
    [0x110783526410, 0x120236524801, 0x131442685310, 0x140321538460, 0x151784352610,
    0x161783562410, 0x170405184623, 0x181504812356, 0x191434682510, 0x1a1021064538,
    0x1b0442385601, 0xf0101426083, 0x1c0782451360, 0x1d1412583406, 0x1e1323548610, 0x1f0783562410,
    0x200628536401, 0x210525863410, 0x220265423801, 0x230006173248, 0x240532864150,
    0x250784561023], [0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9, 10, 11, 12, 13, 13, 14, 15, 16, 16, 17,
    17, 18, 18, 19, 20, 21]⟩]

/-- The networks of the lemmas of part 1799 are well formed and occur in no representation. -/
theorem dead1799 : ∀ p ∈ lemmas1799.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas62.map (fun l => (l.n, l.code)),
       lemmas65.map (fun l => (l.n, l.code)),
       lemmas108.map (fun l => (l.n, l.code)),
       lemmas109.map (fun l => (l.n, l.code)),
       lemmas124.map (fun l => (l.n, l.code)),
       lemmas141.map (fun l => (l.n, l.code)),
       lemmas142.map (fun l => (l.n, l.code)),
       lemmas161.map (fun l => (l.n, l.code)),
       lemmas1090.map (fun l => (l.n, l.code)),
       lemmas1312.map (fun l => (l.n, l.code)),
       lemmas1451.map (fun l => (l.n, l.code)),
       lemmas1659.map (fun l => (l.n, l.code)),
       lemmas1711.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1769.map (fun l => (l.n, l.code)),
       lemmas1779.map (fun l => (l.n, l.code)),
       lemmas1781.map (fun l => (l.n, l.code)),
       lemmas1785.map (fun l => (l.n, l.code)),
       lemmas1786.map (fun l => (l.n, l.code)),
       lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1790.map (fun l => (l.n, l.code)),
       lemmas1792.map (fun l => (l.n, l.code)),
       lemmas1793.map (fun l => (l.n, l.code)),
       lemmas1798.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 16), (15, 15), (23, 0), (1, 7), (5, 12), (11, 8), (2, 20), (10, 16), (4, 29), (6, 30),
       (6, 31), (0, 17), (8, 28), (13, 3), (0, 18), (23, 1), (7, 7), (16, 7), (21, 9), (17, 25),
       (16, 25), (17, 26), (21, 10), (21, 1), (14, 9), (19, 23), (3, 1), (19, 24), (21, 3),
       (21, 4), (18, 14), (18, 16), (22, 2), (18, 15), (19, 15), (9, 29), (22, 7), (20, 4)])
    (imports :=
      [(8, 0o331314430212113320443311140134432410113113310434134140143143310),
       (8, 0o214313120123131110143224210331433430141113310333321430411241340),
       (8, 0o114234110213132120131344110431423340341311330134331410312441330),
       (8, 0o133113410313344330442133140114413410234132120313414330144344110),
       (8, 0o214313220341414130144344410413131440342144130423133440124412210),
       (8, 0o142433110314432430414132140122444110144344210143312410212344420),
       (8, 0o143213410144434410411333440334124130232141320333334330144312310),
       (8, 0o414414340433314140114334310242343120133134410444132340134333410),
       (8, 0o143342210343414430311413430113333110333441130222143320424133240),
       (8, 0o414314440134131110444444340132334410313114330324342130241433220),
       (8, 0o344334130142133410114334410413432140432314140344333330113342410),
       (8, 0o113143410414443140123213110134414210133443310133424310143143310),
       (8, 0o314114330243144120223214420113313210344113130344423430134134410),
       (6, 0o311440030113300110434001140430043340100434310),
       (8, 0o114334110431132140414344340311331130444314140334331430112434310),
       (7, 0o143143010413140440332103130134013310230412320303414330),
       (8, 0o143413310443331440114333410311443130144134110433331440131344310),
       (8, 0o311314230414433140232431120344334330131142410134344310123331310),
       (8, 0o441433340331413430223341320413441240131343110243133320133441410),
       (8, 0o314231430412134140143414110143222410334313430441343340144124410),
       (8, 0o421143340434131240412331340344314130332412430133334310131332310),
       (8, 0o444113240323114430313444230243413120434113440413143340124444110),
       (8, 0o443143240331344430422343340414111240334432130143434310124414410),
       (8, 0o312313330412324140413432140132132110144133310343242430134314410),
       (8, 0o421444140113321210321241130343443230124431410334223230411444340),
       (8, 0o331134430123214310144411210223213420234324220344143330144124410),
       (8, 0o344321230141343410144424410143431410232234420321443330123242210),
       (8, 0o442213140122334410144332210312422430334134130133332310114344310),
       (8, 0o311414230424133140214131220443344140331114430434313340123331310),
       (8, 0o333411430241344320432443440112341310343132130411442440144433110),
       (8, 0o123443410331344230214343320411441140132434110413431340144442110),
       (8, 0o114334210441433140322434430313131230443342140134343410123313310),
       (8, 0o321343430211324220432341140443331340113432410313233130144433110),
       (8, 0o233144320334243330113423310413114140433423140134443310133213310),
       (8, 0o313441330224334120443313240133444410133433310241333320134143410),
       (8, 0o111333210324314130334141230234134320143334310433114440124413310),
       (8, 0o134434310334423330134324310133144310123344310414233240333213130),
       (8, 0o334423330211344320343244130313441430143233110333423430134443310)])
    (CycleCode.dead_cons dead62 <|
      CycleCode.dead_cons dead65 <|
      CycleCode.dead_cons dead108 <|
      CycleCode.dead_cons dead109 <|
      CycleCode.dead_cons dead124 <|
      CycleCode.dead_cons dead141 <|
      CycleCode.dead_cons dead142 <|
      CycleCode.dead_cons dead161 <|
      CycleCode.dead_cons dead1090 <|
      CycleCode.dead_cons dead1312 <|
      CycleCode.dead_cons dead1451 <|
      CycleCode.dead_cons dead1659 <|
      CycleCode.dead_cons dead1711 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1769 <|
      CycleCode.dead_cons dead1779 <|
      CycleCode.dead_cons dead1781 <|
      CycleCode.dead_cons dead1785 <|
      CycleCode.dead_cons dead1786 <|
      CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1790 <|
      CycleCode.dead_cons dead1792 <|
      CycleCode.dead_cons dead1793 <|
      CycleCode.dead_cons dead1798 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
