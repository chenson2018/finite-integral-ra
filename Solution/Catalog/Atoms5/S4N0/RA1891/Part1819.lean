/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part211
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part214
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part219
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part535
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part561
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part618
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1059
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1061
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1069
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1110
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1135
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1155
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1248
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1269
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1334
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1431
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1455
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1456
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1461
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1478
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1479
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1482
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1571
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1637
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1683
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1762
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1777
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1779
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1818
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1819
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1819. -/
def lemmas1819 : List CycleCode.ChunkLemma :=
  [⟨8, 0o414413240133341110143344310143243410441133440113433410321421130, 0, 1, 1, 2,
    [0x00132516084, 0x11127314586, 0x21052143068, 0x31232417856, 0x41324368157, 0x51035427618,
    0x61347218635, 0x70786752041, 0x81067524318], [0, 0, 1, 2, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨8, 0o414343340413331140333144130114433310424433140133314210231444320, 0, 1, 2, 4,
    [0x91406784315, 0xa1346708315, 0xb1141560387, 0xc0787345602], [0, 1, 2, 0, 2, 0, 1, 3]⟩,
   ⟨8, 0o213341420121224110431333240143131310444421440321233430244314220, 0, 1, 3, 2,
    [0x90417385204, 0xa0357318204, 0xb0150471283, 0xd0171342580, 0xe0136027485], [0, 1, 0, 2, 2,
    3, 4]⟩,
   ⟨8, 0o414332340134123110412424340342134130124312410142242210133214410, 0, 1, 3, 3,
    [0xf1167423081, 0x100536824017, 0x111032610478, 0x121780473526, 0x130221736804,
    0x140074152608, 0x150786704132, 0x160530846217], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨8, 0o344314330441344440134234410143331310434134440434423340134334310, 0, 1, 2, 4,
    [0x171608143672, 0x181210364872, 0x191123471680], [0, 1, 2]⟩,
   ⟨8, 0o313443330113344110443313140314443430143433110443434440134143410, 0, 1, 4, 3,
    [0x1a1563851042, 0x1b1323108675], [0, 1]⟩,
   ⟨8, 0o134421310334324330412114340312444130123232110231212220234143320, 0, 1, 4, 4,
    [0x151783476105, 0x161507863514], [0, 1]⟩,
   ⟨8, 0o231441420334142330411431340433144140331411330431443340442311340, 0, 1, 3, 3,
    [0x1c0323508417, 0x1d1618730425, 0x1e0783714052, 0x1f0225340817, 0x200648307152,
    0x210120731584, 0x221552803471, 0x231442580317, 0x1b1125173084], [0, 1, 2, 3, 4, 5, 6, 6, 7,
    7, 8, 8]⟩,
   ⟨8, 0o414113340114433110324434130334114230241144320143344410433311440, 0, 1, 4, 3,
    [0x240786257140, 0x250781627540, 0x261251276840, 0x231470485612, 0x221421587640,
    0x1b1104126587], [0, 0, 1, 2, 1, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 1819 are well formed and occur in no representation. -/
theorem dead1819 : ∀ p ∈ lemmas1819.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas211.map (fun l => (l.n, l.code)),
       lemmas214.map (fun l => (l.n, l.code)),
       lemmas219.map (fun l => (l.n, l.code)),
       lemmas535.map (fun l => (l.n, l.code)),
       lemmas561.map (fun l => (l.n, l.code)),
       lemmas618.map (fun l => (l.n, l.code)),
       lemmas1059.map (fun l => (l.n, l.code)),
       lemmas1061.map (fun l => (l.n, l.code)),
       lemmas1069.map (fun l => (l.n, l.code)),
       lemmas1110.map (fun l => (l.n, l.code)),
       lemmas1135.map (fun l => (l.n, l.code)),
       lemmas1155.map (fun l => (l.n, l.code)),
       lemmas1248.map (fun l => (l.n, l.code)),
       lemmas1269.map (fun l => (l.n, l.code)),
       lemmas1334.map (fun l => (l.n, l.code)),
       lemmas1431.map (fun l => (l.n, l.code)),
       lemmas1455.map (fun l => (l.n, l.code)),
       lemmas1456.map (fun l => (l.n, l.code)),
       lemmas1461.map (fun l => (l.n, l.code)),
       lemmas1474.map (fun l => (l.n, l.code)),
       lemmas1478.map (fun l => (l.n, l.code)),
       lemmas1479.map (fun l => (l.n, l.code)),
       lemmas1482.map (fun l => (l.n, l.code)),
       lemmas1571.map (fun l => (l.n, l.code)),
       lemmas1599.map (fun l => (l.n, l.code)),
       lemmas1637.map (fun l => (l.n, l.code)),
       lemmas1683.map (fun l => (l.n, l.code)),
       lemmas1762.map (fun l => (l.n, l.code)),
       lemmas1777.map (fun l => (l.n, l.code)),
       lemmas1779.map (fun l => (l.n, l.code)),
       lemmas1818.map (fun l => (l.n, l.code))])
    (refs :=
      [(16, 29), (7, 31), (6, 25), (30, 0), (28, 1), (27, 20), (17, 28), (0, 21), (26, 1),
       (2, 26), (2, 27), (30, 3), (29, 23), (8, 11), (1, 7), (22, 11), (23, 7), (13, 18),
       (12, 16), (4, 11), (5, 26), (30, 8), (23, 8), (15, 26), (30, 9), (14, 21), (9, 28),
       (30, 7), (3, 22), (21, 26), (22, 27), (24, 12), (18, 29), (25, 21), (11, 3), (24, 21),
       (10, 6), (20, 25), (19, 20)])
    (imports :=
      [(8, 0o444312140313124430314214130432333140123114310122222210114133210),
       (8, 0o131342410343123330313241430442333140124413410112222210243434120),
       (8, 0o441331240133142410434321340124233310142314210111434410222222120),
       (8, 0o313333430311444130431143140424331340113341210233414120144433310),
       (8, 0o334414130141413310433334440331341330222143320444131240113332410),
       (8, 0o313343330141142110334413430141431310344414430333441430232144320),
       (8, 0o334441130144331310144344410233444420331434330411333340311441130),
       (8, 0o412313240413134140112432110341333130141112410233341420324331330),
       (8, 0o314443330113344110413424140331443130144433310333441430234244320),
       (8, 0o142332310311443430134412110213231320134344110242443320133124410),
       (8, 0o133213410313443330414413140232323120132144310243442320143132410),
       (8, 0o341312330142234410334211430141332310324124430242321220134134410),
       (8, 0o341142330341434430133441410314111330443443140132344410334413330),
       (8, 0o133414410433322340143443310441143440122133410134241210342412330),
       (8, 0o144314310422231440241334220443132440331121430144333310131311410),
       (8, 0o341341230344412430341121430134134410312441330411114140422212140),
       (8, 0o411342340113324110313321130441333140124433410132231210234234320),
       (8, 0o132344110113344310244322120122433410144434210314432430114244110),
       (8, 0o412144240143234110343342430414313440113423110214334120124433110),
       (8, 0o131134410222312320341341230414312440133331110334134330142433310),
       (8, 0o421343140244313220412131440212334120143432110323112430313333230),
       (8, 0o113133310433241140342333330114413410234322120213434320131344110),
       (8, 0o433412340313413330113323110342443130124143410132132210233244320),
       (8, 0o214334420343141130443334440133333410143313310444433440141333410),
       (8, 0o143433310334244430113433310314444130433323140143444310134343410),
       (8, 0o331344430144133310343441430344434430331413430134344310243441320),
       (8, 0o411331440133441110343441330413433440133343110331443330141443310),
       (8, 0o133443410341433330143443410334141430133443310413344340143413110),
       (8, 0o313134430111434110344433130314411430133344110314344330144343110),
       (8, 0o414343340114213110331344130134134310144421310433134440133414310),
       (8, 0o133234110434113340114343310344424130143314410334134430113443310),
       (8, 0o133314410143443310414343440113133110344144130334433430143414310),
       (8, 0o241134320431341440143131310443311440134333410444413340131334410),
       (8, 0o343411330414331440413313140314444130433133140441334340231143420),
       (8, 0o134134310344433330411444440113314110334341130144343310133434410),
       (8, 0o431134140134433310141341310434414440133341310434334340113443310),
       (8, 0o114433410414313140411344140143344110343331430443133440143433410),
       (8, 0o312443430313444130441132140143443410143441410333413430144343310),
       (8, 0o331134430144433310132431410313414330114342110434343140143344310)])
    (CycleCode.dead_cons dead211 <|
      CycleCode.dead_cons dead214 <|
      CycleCode.dead_cons dead219 <|
      CycleCode.dead_cons dead535 <|
      CycleCode.dead_cons dead561 <|
      CycleCode.dead_cons dead618 <|
      CycleCode.dead_cons dead1059 <|
      CycleCode.dead_cons dead1061 <|
      CycleCode.dead_cons dead1069 <|
      CycleCode.dead_cons dead1110 <|
      CycleCode.dead_cons dead1135 <|
      CycleCode.dead_cons dead1155 <|
      CycleCode.dead_cons dead1248 <|
      CycleCode.dead_cons dead1269 <|
      CycleCode.dead_cons dead1334 <|
      CycleCode.dead_cons dead1431 <|
      CycleCode.dead_cons dead1455 <|
      CycleCode.dead_cons dead1456 <|
      CycleCode.dead_cons dead1461 <|
      CycleCode.dead_cons dead1474 <|
      CycleCode.dead_cons dead1478 <|
      CycleCode.dead_cons dead1479 <|
      CycleCode.dead_cons dead1482 <|
      CycleCode.dead_cons dead1571 <|
      CycleCode.dead_cons dead1599 <|
      CycleCode.dead_cons dead1637 <|
      CycleCode.dead_cons dead1683 <|
      CycleCode.dead_cons dead1762 <|
      CycleCode.dead_cons dead1777 <|
      CycleCode.dead_cons dead1779 <|
      CycleCode.dead_cons dead1818 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
