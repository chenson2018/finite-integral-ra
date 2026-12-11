/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part33
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part43
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part63
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part106
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part113
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part142
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part147
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part152
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part153
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part161
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part162
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part877
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1046
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1447
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1554
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1617
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1649
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1678
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1704
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1766
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1771
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1774
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1776
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1778
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1782
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1783
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1785
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1786
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1796
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1797
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1802
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1803
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1803. -/
def lemmas1803 : List CycleCode.ChunkLemma :=
  [⟨8, 0o411423140331234130242131320212341420433222140313312330114333110, 0, 1, 4, 4,
    [0x00785740361, 0x11065417038, 0x20570815436, 0x30164705183, 0x41075016438, 0x50648632710,
    0x60565831407, 0x70430485716, 0x80554861730, 0x90167543081, 0xa1145016783, 0xb1234276801,
    0xc1780157436, 0xd1787346501, 0xe0451480763, 0xf1151032786], [0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 9,
    10, 11, 12, 11, 13, 6, 14, 15]⟩,
   ⟨8, 0o133324410234434320241143320111434410241241120424311440144441210, 0, 1, 3, 3,
    [0xe1430281467, 0x101436582710, 0x81532860471, 0x71471283406, 0xc0781034276, 0x91164327180,
    0x110174105386, 0x121110453786, 0x131648167203, 0x141067243108, 0x150007154368, 0x10063204178,
    0x51628675401, 0x01783421760, 0x61563870214, 0xd0784726310, 0x21541803276, 0x160001543678,
    0x31162413087], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 13, 14, 16, 16, 17, 18,
    18]⟩,
   ⟨8, 0o343113330141322410134413410341411330341134430313241430432141140, 0, 1, 3, 4,
    [0x171447182350, 0x180120537481, 0x190782614037, 0x1a0447281603, 0x1b1546837102,
    0x1c0162170384, 0x1d1314028673, 0x1e0532867041, 0x1f1320718645, 0x201781564072,
    0x210261374820, 0x220403287641], [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
   ⟨8, 0o431434340323314330344441230334443430113334310314144130134443110, 0, 1, 4, 2,
    [0x230432580147, 0x241326518074, 0x251608152374, 0x260260251874, 0x270608321674,
    0x280462180574, 0x290221605847, 0x2a1781437620, 0x2b1461387402, 0x2c0306218547,
    0x2d0214736802, 0x2e0576814302, 0x2f0785021674, 0x300305238174, 0x310302618547,
    0x320618457320, 0x330618532074], [0, 0, 1, 2, 3, 2, 4, 5, 6, 4, 7, 8, 9, 5, 10, 11, 12, 13,
    14, 13, 15, 15, 12, 16, 14, 16]⟩]

/-- The networks of the lemmas of part 1803 are well formed and occur in no representation. -/
theorem dead1803 : ∀ p ∈ lemmas1803.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas33.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code)),
       lemmas106.map (fun l => (l.n, l.code)),
       lemmas108.map (fun l => (l.n, l.code)),
       lemmas113.map (fun l => (l.n, l.code)),
       lemmas142.map (fun l => (l.n, l.code)),
       lemmas147.map (fun l => (l.n, l.code)),
       lemmas152.map (fun l => (l.n, l.code)),
       lemmas153.map (fun l => (l.n, l.code)),
       lemmas161.map (fun l => (l.n, l.code)),
       lemmas162.map (fun l => (l.n, l.code)),
       lemmas877.map (fun l => (l.n, l.code)),
       lemmas1046.map (fun l => (l.n, l.code)),
       lemmas1447.map (fun l => (l.n, l.code)),
       lemmas1451.map (fun l => (l.n, l.code)),
       lemmas1554.map (fun l => (l.n, l.code)),
       lemmas1590.map (fun l => (l.n, l.code)),
       lemmas1617.map (fun l => (l.n, l.code)),
       lemmas1649.map (fun l => (l.n, l.code)),
       lemmas1658.map (fun l => (l.n, l.code)),
       lemmas1678.map (fun l => (l.n, l.code)),
       lemmas1704.map (fun l => (l.n, l.code)),
       lemmas1766.map (fun l => (l.n, l.code)),
       lemmas1771.map (fun l => (l.n, l.code)),
       lemmas1774.map (fun l => (l.n, l.code)),
       lemmas1776.map (fun l => (l.n, l.code)),
       lemmas1778.map (fun l => (l.n, l.code)),
       lemmas1782.map (fun l => (l.n, l.code)),
       lemmas1783.map (fun l => (l.n, l.code)),
       lemmas1785.map (fun l => (l.n, l.code)),
       lemmas1786.map (fun l => (l.n, l.code)),
       lemmas1796.map (fun l => (l.n, l.code)),
       lemmas1797.map (fun l => (l.n, l.code)),
       lemmas1802.map (fun l => (l.n, l.code))])
    (refs :=
      [(19, 19), (26, 8), (20, 24), (34, 0), (7, 8), (0, 1), (31, 17), (19, 18), (27, 7), (18, 8),
       (5, 20), (8, 11), (13, 17), (17, 7), (24, 25), (4, 20), (12, 8), (6, 31), (16, 20),
       (18, 16), (14, 2), (15, 16), (9, 13), (30, 9), (32, 2), (18, 17), (33, 1), (22, 7),
       (25, 23), (21, 6), (23, 27), (24, 9), (17, 8), (21, 25), (34, 1), (34, 2), (10, 14),
       (2, 15), (10, 15), (3, 22), (10, 17), (10, 18), (29, 29), (29, 28), (10, 16), (28, 13),
       (28, 14), (11, 5), (1, 30), (11, 6), (25, 29), (4, 26)])
    (imports :=
      [(8, 0o134413410123431310114434210323243130341144230133343410341321330),
       (8, 0o444331440211431420214234120414331140133344110431324340141333310),
       (8, 0o113114410413334140444133140123313410243134220234313420144333310),
       (8, 0o344333130132242410113344310314332130144323110433434440112434310),
       (8, 0o114313310414233140134434110424334340414124240233344120133334310),
       (8, 0o432112340141344310124342410443311240231134420312433330134431110),
       (8, 0o331334430141231310444431440323431430213324220314343130141343110),
       (8, 0o321443130343114230121231410134343210113411310343124130314333430),
       (8, 0o213114320132123110143343310341412430331113430414231340333441130),
       (8, 0o433143340114133310243113120231214420333413330413311340433123140),
       (8, 0o242411220414143440131342110443444340311111430431433140423441340),
       (8, 0o233134420114142310224143120341414230134314410334411330142444310),
       (8, 0o331413430141443310142441410123441410133142210243443320143443410),
       (8, 0o433113340313114330213443120424213140434113240413144340134424110),
       (8, 0o121313410241333220131321410441331340143131410443331440143233410),
       (8, 0o143213410144434410411333440334124130232141320333334330144312310),
       (8, 0o331243130213143320314131130144423110232414420333414330113342310),
       (8, 0o344334130142133410114334410413432140432314140344333330113342410),
       (8, 0o111334410331343130214341320343231130443334440314433430143423110),
       (8, 0o314413130431144140433134340133341310234113320223413320114334210),
       (8, 0o134343310244333320123214410113334210314433130143323110433134440),
       (8, 0o414414340433314140114334310242343120133134410444132340134333410),
       (8, 0o144144310114343410242314120133314410433432340144433310133133410),
       (8, 0o411341340431134140343331330122431410431413240411332340134341110),
       (8, 0o143141310113434410341343130132413410343441330111332410434443140),
       (8, 0o114332410334131130242134320144334410433312440132314310141333310),
       (8, 0o341144330143331410133131410413313340244433120214313420131334110),
       (8, 0o334413330114224310433414140131444310441123340343241430134141410),
       (8, 0o323211430311334230344413130311321430134134110231341320144134310),
       (8, 0o134324310331344330142414310441431440132232410414441340134142110),
       (8, 0o321113430331143230213141320324211130333113230443414340143423410),
       (8, 0o114443310434231140414434340321344130144424210313341430131334110),
       (8, 0o341443430321344430111331210324441130343431230413434440144343110),
       (8, 0o213413220431434140133313310311341330144143110433331440124134310),
       (8, 0o113324410331134130413433340411431140333213130424341340144343210),
       (8, 0o143313410411333440144333110421431440143134210443331440143343410),
       (8, 0o434114440411332340313444130213311120312133130434343140142432310),
       (8, 0o313144330211432120341333130334411430144441310344334430132344410),
       (8, 0o433124240141434310431333440413311340244241120124333410124334210),
       (8, 0o431143440122112310113431210333312130144413310423143440142334210),
       (8, 0o312434230321433130214442220411241140434344140334341330123424310),
       (8, 0o331423330114244310433241140444344340133223410213424320134433110),
       (8, 0o221122320313141230412431140341413130344212430432441440131344310),
       (8, 0o144323410123314410134414210123233310144234210343143430144124410),
       (8, 0o411444340311324130324331130244441220121434410334234230134341310),
       (8, 0o441121340132143410444331340313112430143214110431433440133313310),
       (8, 0o444143340212343420211434120411312140343431130313441430133333110),
       (8, 0o143211210444333440114343410333324130144134310421333440123434210),
       (8, 0o413413440441433140133333410114341310242143120443334440143332410),
       (8, 0o141444310333433430123241310244443220121443410334324230133441310),
       (8, 0o244413120114334410313344130344444130433133440133334310114443310),
       (8, 0o241314420133442410444331340134333410133144310344434330142333410)])
    (CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead106 <|
      CycleCode.dead_cons dead108 <|
      CycleCode.dead_cons dead113 <|
      CycleCode.dead_cons dead142 <|
      CycleCode.dead_cons dead147 <|
      CycleCode.dead_cons dead152 <|
      CycleCode.dead_cons dead153 <|
      CycleCode.dead_cons dead161 <|
      CycleCode.dead_cons dead162 <|
      CycleCode.dead_cons dead877 <|
      CycleCode.dead_cons dead1046 <|
      CycleCode.dead_cons dead1447 <|
      CycleCode.dead_cons dead1451 <|
      CycleCode.dead_cons dead1554 <|
      CycleCode.dead_cons dead1590 <|
      CycleCode.dead_cons dead1617 <|
      CycleCode.dead_cons dead1649 <|
      CycleCode.dead_cons dead1658 <|
      CycleCode.dead_cons dead1678 <|
      CycleCode.dead_cons dead1704 <|
      CycleCode.dead_cons dead1766 <|
      CycleCode.dead_cons dead1771 <|
      CycleCode.dead_cons dead1774 <|
      CycleCode.dead_cons dead1776 <|
      CycleCode.dead_cons dead1778 <|
      CycleCode.dead_cons dead1782 <|
      CycleCode.dead_cons dead1783 <|
      CycleCode.dead_cons dead1785 <|
      CycleCode.dead_cons dead1786 <|
      CycleCode.dead_cons dead1796 <|
      CycleCode.dead_cons dead1797 <|
      CycleCode.dead_cons dead1802 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
