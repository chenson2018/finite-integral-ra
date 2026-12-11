/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part973
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part991
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part998
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1271
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2618
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2620
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2622
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2624
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2625
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2626
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2627
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2628
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2630
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2633
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2641
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2644
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2645
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2645. -/
def lemmas2645 : List CycleCode.ChunkLemma :=
  [⟨8, 0o134113310312313330414144140134312110223134320323114230133433210, 0, 1, 4, 3,
    [0x00207426851, 0x11100016582, 0x20117306485, 0x31401587462, 0x41100067485, 0x50200074801,
    0x61784012756, 0x71400087401, 0x80527806415, 0x91628751634], [0, 1, 2, 3, 4, 0, 5, 2, 5, 6, 7,
    4, 8, 9]⟩,
   ⟨8, 0o111333410344314130314311430231334120123334310443131240144133410, 0, 1, 2, 4,
    [0xa1442683705, 0xb1343728605, 0xc1476280341], [0, 1, 2]⟩,
   ⟨8, 0o213321420313324130344233130412133440224234120241222220144314410, 0, 1, 3, 3,
    [0xd1535806417, 0xe0628403571, 0xf0476384051, 0x100648653071, 0x110005476138, 0x121001456738,
    0x131054601728, 0x141476581340, 0x150783167504, 0x160361538704], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 6, 0]⟩,
   ⟨8, 0o311424430424133140421431240411344240113211110444341140143333410, 0, 1, 4, 3,
    [0x40300028510, 0x51300028501, 0x71400086501, 0x170506831075, 0x70200052801, 0x40300078510,
    0x10300078510, 0x70100074083, 0x11100010386, 0x180301468735, 0x191658731062], [0, 0, 1, 1, 2,
    3, 4, 1, 5, 2, 6, 4, 1, 1, 5, 2, 5, 7, 8, 1, 8, 9, 8, 8, 8, 8, 1, 8, 8, 5, 10, 1, 4, 1, 6,
    4]⟩]

/-- The networks of the lemmas of part 2645 are well formed and occur in no representation. -/
theorem dead2645 : ∀ p ∈ lemmas2645.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas973.map (fun l => (l.n, l.code)),
       lemmas991.map (fun l => (l.n, l.code)),
       lemmas998.map (fun l => (l.n, l.code)),
       lemmas1271.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2503.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2618.map (fun l => (l.n, l.code)),
       lemmas2620.map (fun l => (l.n, l.code)),
       lemmas2622.map (fun l => (l.n, l.code)),
       lemmas2624.map (fun l => (l.n, l.code)),
       lemmas2625.map (fun l => (l.n, l.code)),
       lemmas2626.map (fun l => (l.n, l.code)),
       lemmas2627.map (fun l => (l.n, l.code)),
       lemmas2628.map (fun l => (l.n, l.code)),
       lemmas2630.map (fun l => (l.n, l.code)),
       lemmas2633.map (fun l => (l.n, l.code)),
       lemmas2641.map (fun l => (l.n, l.code)),
       lemmas2644.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 3), (4, 5), (16, 30), (19, 14), (6, 0), (8, 6), (21, 0), (9, 4), (12, 24), (13, 7),
       (21, 1), (15, 27), (13, 10), (1, 15), (0, 9), (21, 3), (3, 30), (18, 18), (17, 8), (2, 2),
       (14, 18), (20, 4), (11, 15), (5, 13), (21, 4), (10, 1)])
    (imports :=
      [(8, 0o332344130411433340313442130314331130131443110334344330113431310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o321143130131443210321311330334411230133441310143434310113143410),
       (8, 0o133444210144314310143433410341144430311433430144141110424311440),
       (5, 0o114400010334000130430004340100044310), (5, 0o413300040134000110430003340100034310),
       (8, 0o434231140434331340124344310441124240134334410411331340411414140),
       (5, 0o143400010344000430430003440100044310),
       (8, 0o142333410431433440413332340331431130113343310443331140143343410),
       (8, 0o313442430344314130441133440141344410123431410212111220144333110),
       (8, 0o432214440411433340231342120212421320441141140314332430143441110),
       (8, 0o214234420412341140411314140143322110324331430344433230141134410),
       (8, 0o141341410433331440131431310224333320441431240221344420141331210),
       (8, 0o313432430144421110412443440311344130122342110242241220141432410),
       (8, 0o114242210231133120143324310434121440432413340122334310123212210),
       (8, 0o231341120311432330144421110232331420132444310311342330212232120),
       (8, 0o213413220121333110334223230431241340432134340413321340123222110),
       (8, 0o314414330313242130312424130213143120233122120234443320132213310),
       (8, 0o114333410222124120414324240413232140244314120443233440144224410),
       (8, 0o444213140112414410322414130133422210124142310233143220114144310),
       (8, 0o211144320412413140223441120414412240221443120334144230133441310),
       (8, 0o131423310233444320212121320234143120143242310333414430134213310),
       (8, 0o233324120223112320421333240134433210133211310434134340112343310),
       (7, 0o443334040134330410134203310144034310430334440104324310),
       (8, 0o133443310133414310211443320434443140333441330413144340234443120),
       (8, 0o412343140444334140333422430143134310143433410433343440114213310)])
    (CycleCode.dead_cons dead973 <|
      CycleCode.dead_cons dead991 <|
      CycleCode.dead_cons dead998 <|
      CycleCode.dead_cons dead1271 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2503 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2618 <|
      CycleCode.dead_cons dead2620 <|
      CycleCode.dead_cons dead2622 <|
      CycleCode.dead_cons dead2624 <|
      CycleCode.dead_cons dead2625 <|
      CycleCode.dead_cons dead2626 <|
      CycleCode.dead_cons dead2627 <|
      CycleCode.dead_cons dead2628 <|
      CycleCode.dead_cons dead2630 <|
      CycleCode.dead_cons dead2633 <|
      CycleCode.dead_cons dead2641 <|
      CycleCode.dead_cons dead2644 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
