/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part200
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part363
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part394
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part418
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part756
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1074
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1078
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1141
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1148
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1209
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1218
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1284
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1332
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1333
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1355
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1431
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1559
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1580
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1606
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1615
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1679
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1688
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1722
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1736
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1779
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1832
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1834
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1866
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1867
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1874
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1879
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1880
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1881
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1882
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1884
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1885
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1885. -/
def lemmas1885 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413133440433311140433233340112313310232333120113122310341332130, 0, 1, 4, 4,
    [0x01787510624, 0x11576850241, 0x21473582460, 0x30141702685, 0x41376028541, 0x50527841506,
    0x61524856037, 0x70784253706, 0x80306758124, 0x90404285176, 0xa1785347260, 0xb1016472058,
    0xc0550842167, 0xd1161472085, 0xe1274156820, 0xf0200756820, 0xf0000067548, 0x101012076548,
    0x111361578042], [0, 1, 2, 0, 1, 3, 4, 5, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 8,
    9, 18]⟩,
   ⟨7, 0o431441040341340330441101440143041410320431430301413230, 0, 1, 1, 3, [0x121667150423,
    0x130264135702, 0x140253206741, 0x151262351740, 0x161657621304, 0x170165012374], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨8, 0o331134130413214340211331120233313120233321320124133310414333240, 0, 1, 3, 4,
    [0x180551862307, 0x190210726835, 0x1a1467081235, 0x1b0565801237, 0x1c1003107658,
    0xf1100163785], [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o431314240314434330341431130334434430233141320314344330124343110, 0, 1, 3, 2,
    [0x1d1004062158, 0x1c1105602483, 0x1e1050126438, 0x1f1658210746], [0, 0, 1, 2, 3]⟩,
   ⟨8, 0o441134340312114430324311130344312230132314410344134330134132410, 0, 1, 4, 4,
    [0x200041620578, 0x211225406837, 0x220125614087, 0x230500846750], [0, 1, 2, 3]⟩,
   ⟨8, 0o144113410414333440314314130431214140334134330413331340143124110, 0, 1, 3, 2,
    [0x240261427835, 0x250414687253, 0x261210456823], [0, 1, 2]⟩,
   ⟨8, 0o421114340144133210314211430341314130334114430434321340133134310, 0, 1, 2, 3,
    [0x240240137826, 0x250401487362, 0x261205164832], [0, 1, 2]⟩,
   ⟨8, 0o441313340144333410134341410143434310341134430123333410133441210, 0, 1, 3, 2,
    [0x270658673401, 0x250412784365, 0x280668201735], [0, 1, 2]⟩,
   ⟨8, 0o411431340133334110431341340124343310143331210411334440334433130, 0, 1, 4, 4,
    [0x290223470816, 0x2a1260423817, 0x2b0638156702, 0x2c1072341068], [0, 1, 2, 3]⟩,
   ⟨8, 0o431311340313344330441341140133233410431131340431433340134421310, 0, 1, 3, 3,
    [0x2d0561804325, 0x2a1516843052], [0, 1]⟩,
   ⟨8, 0o341141330411434440333311130442311340124443410431332240134134310, 0, 1, 3, 3,
    [0x2e1452081463, 0x2f0136051784], [0, 1]⟩,
   ⟨8, 0o331422130431124340141211310321441430243211220422221440414143240, 0, 1, 3, 3,
    [0x301257160834, 0x310561803754, 0x320306378214, 0x330326308541, 0x340506802314], [0, 1, 2, 3,
    4, 4, 0]⟩]

/-- The networks of the lemmas of part 1885 are well formed and occur in no representation. -/
theorem dead1885 : ∀ p ∈ lemmas1885.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas200.map (fun l => (l.n, l.code)),
       lemmas363.map (fun l => (l.n, l.code)),
       lemmas394.map (fun l => (l.n, l.code)),
       lemmas418.map (fun l => (l.n, l.code)),
       lemmas498.map (fun l => (l.n, l.code)),
       lemmas756.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1074.map (fun l => (l.n, l.code)),
       lemmas1078.map (fun l => (l.n, l.code)),
       lemmas1141.map (fun l => (l.n, l.code)),
       lemmas1148.map (fun l => (l.n, l.code)),
       lemmas1209.map (fun l => (l.n, l.code)),
       lemmas1218.map (fun l => (l.n, l.code)),
       lemmas1284.map (fun l => (l.n, l.code)),
       lemmas1332.map (fun l => (l.n, l.code)),
       lemmas1333.map (fun l => (l.n, l.code)),
       lemmas1355.map (fun l => (l.n, l.code)),
       lemmas1428.map (fun l => (l.n, l.code)),
       lemmas1431.map (fun l => (l.n, l.code)),
       lemmas1559.map (fun l => (l.n, l.code)),
       lemmas1580.map (fun l => (l.n, l.code)),
       lemmas1606.map (fun l => (l.n, l.code)),
       lemmas1615.map (fun l => (l.n, l.code)),
       lemmas1679.map (fun l => (l.n, l.code)),
       lemmas1688.map (fun l => (l.n, l.code)),
       lemmas1722.map (fun l => (l.n, l.code)),
       lemmas1736.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1779.map (fun l => (l.n, l.code)),
       lemmas1832.map (fun l => (l.n, l.code)),
       lemmas1834.map (fun l => (l.n, l.code)),
       lemmas1866.map (fun l => (l.n, l.code)),
       lemmas1867.map (fun l => (l.n, l.code)),
       lemmas1874.map (fun l => (l.n, l.code)),
       lemmas1879.map (fun l => (l.n, l.code)),
       lemmas1880.map (fun l => (l.n, l.code)),
       lemmas1881.map (fun l => (l.n, l.code)),
       lemmas1882.map (fun l => (l.n, l.code)),
       lemmas1884.map (fun l => (l.n, l.code))])
    (refs :=
      [(38, 0), (31, 12), (14, 16), (34, 5), (37, 3), (33, 7), (31, 19), (37, 4), (15, 7),
       (19, 4), (8, 0), (28, 30), (6, 8), (30, 7), (18, 16), (29, 0), (17, 24), (23, 6), (26, 17),
       (38, 2), (36, 0), (21, 18), (13, 18), (32, 5), (19, 17), (34, 11), (37, 22), (25, 13),
       (38, 5), (22, 2), (16, 20), (35, 29), (3, 21), (38, 8), (3, 22), (27, 3), (10, 11),
       (38, 13), (0, 31), (4, 12), (1, 2), (7, 3), (38, 14), (32, 26), (11, 7), (9, 28), (2, 13),
       (38, 20), (38, 21), (20, 11), (5, 9), (12, 10), (24, 29)])
    (imports :=
      [(8, 0o413311340143344110243433420411233440114133110441441140134324410),
       (8, 0o341344430431441440131331310443231340144441410114433410241324120),
       (8, 0o114443310412142140143344110133342410141413310443433440132431410),
       (8, 0o233134420331142330434313340114311310313314130444434140142133410),
       (8, 0o334414430141341310134444410241141320133134410324441330241413220),
       (8, 0o321131330333144230441431340243313420231311420341443330134331410),
       (8, 0o124412410134414210113344310344144130143143410232134420144413310),
       (8, 0o121434310141333210323131430313441230123333110444313240133343410),
       (8, 0o143431310441133440133333410123441310444313240121333410133344210),
       (8, 0o314334130144233110431334440143334310214321420314333130413334140),
       (8, 0o113433310431434140112423310414441140433342140413344340134243110),
       (8, 0o124142310434131240414314340431414140143414310432331440131143310),
       (8, 0o314324130431314140144334310123331410133234210134133310414333340),
       (8, 0o143413310241432420414133440434141140134144310343314330132314410),
       (8, 0o441314340234114420213141320334434130141113310334114430134441310),
       (6, 0o143340010443300440131003410440033340100431410),
       (8, 0o144122310144413410314434430314414130344244130332144430133344310),
       (8, 0o133314410243421320114343410434433140333144330414234340141443110),
       (8, 0o433143140431314340441433340341311430124431410333141230114334310),
       (8, 0o341441430143314410433331440443143340241433420111133410244311120),
       (8, 0o414413340131144110242434320111341410434112140433441340134334310),
       (8, 0o313334130114232110334343130414334340414324140314334130112434110),
       (8, 0o131433410434112340331141330412344340341311130433112440142431310),
       (8, 0o414413340431413140323114330343141230144143410443113440233114420),
       (8, 0o344113330411344440111334110234311120223131320313434230134333110),
       (8, 0o441143340124333410331131230212114320134431110443312340133314410),
       (8, 0o431124340143414310432441440313313330144242110214143420134434110),
       (8, 0o434123340433113340341414330423113440134211210233143320133114310),
       (7, 0o441413040331430430134401310442041340340144430103342410),
       (7, 0o314343030311440130344104130414031440320444130103414210),
       (8, 0o431443340113344310443421140342443430131433410433442340134241310),
       (8, 0o313444430424134140411433240133444110233411320134343310144343310),
       (8, 0o414331340131344110143424310443131440134333410411443340134214110),
       (8, 0o333141430414123340414413140332414130123414310311242230143143110),
       (8, 0o413443340333114130114243310414443140331414130433124340134441310),
       (6, 0o311440030113300110434001140430043340100434310),
       (8, 0o313114430143233110343433430113413410314123130314343130143344110),
       (8, 0o132343310134334310113442310321334130141433210433341440134431310),
       (8, 0o114423410214413120414434140313144130143244110343143430443313440),
       (8, 0o314314330111332110444334140313331430114134110434333140132334310),
       (8, 0o133344110332143330211343320131432110343411330344431430313443430),
       (8, 0o123124310143143210133433410311413330434213140414441340333344130),
       (8, 0o344414330414344440214314120123444110133134210344433330134143410),
       (8, 0o143343110431143440331343330114131310443411140333434430113413310),
       (8, 0o431143340123144310134411210344413330443414440333444430134143310),
       (8, 0o414133340313343130321144130213413220134331110443413340133444410),
       (8, 0o411443440413331140414331140413443140242434120133333410141342310),
       (8, 0o143213410443341440113333410342323130132133410413432340141332110),
       (8, 0o423143140241231220234313420341411330443424440113331410411143140),
       (8, 0o234134320344221330311344430311414130443321140314231430131443110),
       (8, 0o431324440133123310412431340222133120134212210424242340143314210),
       (8, 0o122112410143432210344342430314413430313144130122334110142443210),
       (7, 0o341123030314340430234401120242014320430234440103442310)])
    (CycleCode.dead_cons dead200 <|
      CycleCode.dead_cons dead363 <|
      CycleCode.dead_cons dead394 <|
      CycleCode.dead_cons dead418 <|
      CycleCode.dead_cons dead498 <|
      CycleCode.dead_cons dead756 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1074 <|
      CycleCode.dead_cons dead1078 <|
      CycleCode.dead_cons dead1141 <|
      CycleCode.dead_cons dead1148 <|
      CycleCode.dead_cons dead1209 <|
      CycleCode.dead_cons dead1218 <|
      CycleCode.dead_cons dead1284 <|
      CycleCode.dead_cons dead1332 <|
      CycleCode.dead_cons dead1333 <|
      CycleCode.dead_cons dead1355 <|
      CycleCode.dead_cons dead1428 <|
      CycleCode.dead_cons dead1431 <|
      CycleCode.dead_cons dead1559 <|
      CycleCode.dead_cons dead1580 <|
      CycleCode.dead_cons dead1606 <|
      CycleCode.dead_cons dead1615 <|
      CycleCode.dead_cons dead1679 <|
      CycleCode.dead_cons dead1688 <|
      CycleCode.dead_cons dead1722 <|
      CycleCode.dead_cons dead1736 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1779 <|
      CycleCode.dead_cons dead1832 <|
      CycleCode.dead_cons dead1834 <|
      CycleCode.dead_cons dead1866 <|
      CycleCode.dead_cons dead1867 <|
      CycleCode.dead_cons dead1874 <|
      CycleCode.dead_cons dead1879 <|
      CycleCode.dead_cons dead1880 <|
      CycleCode.dead_cons dead1881 <|
      CycleCode.dead_cons dead1882 <|
      CycleCode.dead_cons dead1884 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
