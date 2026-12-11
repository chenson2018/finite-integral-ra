/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part990
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1930
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2086
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2281
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2323
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2334
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2398
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2430
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2464
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2492
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2504
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2577
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2579
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2606
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2616
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2623
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2624
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2625
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2628
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2628. -/
def lemmas2628 : List CycleCode.ChunkLemma :=
  [⟨8, 0o114331410411444140441334140314331430131341110231434320144331310, 0, 1, 4, 3,
    [0x00300068410, 0x10475480163, 0x21780257164, 0x30200054801, 0x31300068401, 0x40317058346,
    0x50200046801], [0, 1, 2, 3, 4, 4, 5, 6, 3, 4, 4, 1]⟩,
   ⟨8, 0o421132440143113210333441430414113340134313110332144330143414310, 0, 1, 3, 4,
    [0x61300028310, 0x01300028310, 0x30300028301, 0x51200032801, 0x61100042085, 0x50400085301,
    0x11465380124, 0x71131620587], [0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 7, 4]⟩,
   ⟨8, 0o441311340323244430141131210334433430244121320441414440334344430, 0, 1, 3, 4,
    [0x80176421580, 0x91335208617, 0xa1638027461, 0x91367208315, 0xb0046517208, 0x51100074083,
    0xc0260574813, 0xb0026517408, 0xd0785603271, 0xe0372308461, 0xd0787306251], [0, 1, 2, 3, 4, 5,
    5, 3, 6, 7, 8, 9, 10, 6]⟩,
   ⟨8, 0o333442330424331340234343220112444310343434130412332440131443110, 0, 1, 3, 3,
    [0x61400083510, 0x51300058301, 0xf1131752086, 0x100421087543], [0, 0, 0, 0, 1, 1, 1, 1, 0, 0,
    1, 1, 2, 3, 1, 1, 0, 0, 1, 1, 1, 1]⟩,
   ⟨8, 0o423142340434324240131423310442414340113431410232242120134243310, 0, 1, 4, 4,
    [0x110003276418, 0x31200064837, 0x31200046832, 0x121265470832], [0, 1, 2, 3]⟩,
   ⟨8, 0o341414330313444430314141130232343120333144330214412320134433110, 0, 1, 4, 3,
    [0x130781764503, 0x50400086710, 0x141517856430, 0x30200037801], [0, 1, 2, 3, 1]⟩,
   ⟨8, 0o243413120431232440434343340314341330341124130333334430112431310, 0, 1, 4, 4,
    [0x50300058410, 0x150101257483, 0x161047153028, 0x60400085410, 0x50300048501, 0x170445386021,
    0x180783065124], [0, 1, 0, 0, 2, 2, 3, 3, 4, 4, 0, 0, 5, 5, 3, 3, 4, 4, 0, 0, 6, 6, 3, 3, 3,
    3, 3]⟩,
   ⟨8, 0o441433340113434410231441120134243310343341330423344440134423210, 0, 1, 3, 2,
    [0x191371048356, 0x1a1505821764, 0x1b1784763051, 0x1c0638470156, 0x1d0207431865,
    0x1e0052310768], [0, 1, 2, 3, 1, 4, 0, 5]⟩,
   ⟨8, 0o114333410222124120414324240413232140244314120443233440144224410, 0, 1, 3, 4,
    [0x00200042875, 0x50400083701, 0x1f1618407532, 0x200105172486, 0x210784365701], [0, 1, 2, 0,
    3, 4]⟩]

/-- The networks of the lemmas of part 2628 are well formed and occur in no representation. -/
theorem dead2628 : ∀ p ∈ lemmas2628.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas990.map (fun l => (l.n, l.code)),
       lemmas1522.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1930.map (fun l => (l.n, l.code)),
       lemmas2086.map (fun l => (l.n, l.code)),
       lemmas2281.map (fun l => (l.n, l.code)),
       lemmas2323.map (fun l => (l.n, l.code)),
       lemmas2334.map (fun l => (l.n, l.code)),
       lemmas2398.map (fun l => (l.n, l.code)),
       lemmas2426.map (fun l => (l.n, l.code)),
       lemmas2430.map (fun l => (l.n, l.code)),
       lemmas2464.map (fun l => (l.n, l.code)),
       lemmas2492.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2503.map (fun l => (l.n, l.code)),
       lemmas2504.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2577.map (fun l => (l.n, l.code)),
       lemmas2579.map (fun l => (l.n, l.code)),
       lemmas2588.map (fun l => (l.n, l.code)),
       lemmas2606.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2616.map (fun l => (l.n, l.code)),
       lemmas2623.map (fun l => (l.n, l.code)),
       lemmas2624.map (fun l => (l.n, l.code)),
       lemmas2625.map (fun l => (l.n, l.code))])
    (refs :=
      [(13, 0), (25, 19), (9, 30), (16, 6), (12, 0), (21, 4), (2, 5), (22, 23), (0, 20), (17, 25),
       (18, 27), (0, 21), (25, 21), (19, 5), (7, 3), (11, 27), (25, 8), (1, 2), (25, 22), (23, 3),
       (20, 31), (10, 30), (6, 31), (25, 25), (8, 3), (5, 14), (12, 5), (3, 13), (18, 11),
       (14, 27), (25, 27), (24, 19), (4, 10), (15, 22)])
    (imports :=
      [(5, 0o114400010334000130430004340100044310),
       (8, 0o141411310443344440334131430433243340141134310431413440134321310),
       (8, 0o313444430443134140142313410143343410113412410334333130144133310),
       (5, 0o413300040134000110430003340100034310),
       (8, 0o113334410411341140341343130444431440133331410314434330141443110),
       (5, 0o143400010344000430430003440100044310), (5, 0o114400010434000140430004340100044310),
       (8, 0o441343140141332410141331410443431440343431430423333440112343210),
       (8, 0o411142340224314120341141230411414440143431110232111420334443330),
       (8, 0o323143430142413210312313430434412140133442310333134330143143310),
       (8, 0o132444310413143340343342130142343410131413410234432320333431330),
       (8, 0o214134320344241130141324410143414410132321410414433340331242130),
       (8, 0o434214340334334330414144340121324110143134210434311440434433340),
       (8, 0o213134420334141130432443340443314340234312420144443310141434410),
       (8, 0o133414110243324320413343440344343130134133410244234320414434440),
       (8, 0o334443330243144320434144440333343330144414310413413440134434110),
       (8, 0o413441340132324110334433330141442310334434430231241320134344310),
       (8, 0o333441430114413310434213140432144340321444330211122220443111140),
       (8, 0o343313430122141410432333240411332340344112130333431430141334310),
       (8, 0o343124130442113440314343430134312110332214330414134340313432130),
       (8, 0o341324130334134430244131320441334440143214410244311420414333440),
       (8, 0o134134110333444330411134340443313140344341430334413430114334310),
       (8, 0o433441440433113340431433340433443340142411310431143440143342310),
       (8, 0o433331440334443330211343320143434110223341420311433230343443130),
       (8, 0o144344310113433410241334120432333440344441330344332430133334410),
       (8, 0o441133340132334410244331320212112420131334110443332340134311410),
       (8, 0o342143230313312430122122110343413230443432440313113430122243110),
       (8, 0o214143220111223110334344130431411340443424340313231430323443130),
       (8, 0o414343340213241120124214110334433230144424310433424440131144310),
       (8, 0o323134430143144210142123410443313440234312420344413330144234410),
       (8, 0o134441410342342330434314440133242310343434330421433440142123210),
       (8, 0o341443330143144410233311420323343330144413210133433410234134320),
       (8, 0o214423420314412130343424130344144430131243410323144330142211210),
       (8, 0o331343430424423340213441220214234120123443110433244240143423310)])
    (CycleCode.dead_cons dead990 <|
      CycleCode.dead_cons dead1522 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1930 <|
      CycleCode.dead_cons dead2086 <|
      CycleCode.dead_cons dead2281 <|
      CycleCode.dead_cons dead2323 <|
      CycleCode.dead_cons dead2334 <|
      CycleCode.dead_cons dead2398 <|
      CycleCode.dead_cons dead2426 <|
      CycleCode.dead_cons dead2430 <|
      CycleCode.dead_cons dead2464 <|
      CycleCode.dead_cons dead2492 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2503 <|
      CycleCode.dead_cons dead2504 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2577 <|
      CycleCode.dead_cons dead2579 <|
      CycleCode.dead_cons dead2588 <|
      CycleCode.dead_cons dead2606 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2616 <|
      CycleCode.dead_cons dead2623 <|
      CycleCode.dead_cons dead2624 <|
      CycleCode.dead_cons dead2625 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
