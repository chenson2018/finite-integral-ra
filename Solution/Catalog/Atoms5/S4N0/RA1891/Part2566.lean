/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part162
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part205
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part465
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part485
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part575
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part933
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part966
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part968
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1415
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1470
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1697
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1701
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1871
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1879
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1990
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2284
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2334
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2344
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2431
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2501
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2539
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2541
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2543
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2557
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2558
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2559
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2563
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2564
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2565
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2566
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2566. -/
def lemmas2566 : List CycleCode.ChunkLemma :=
  [⟨8, 0o233441320314433330134143110133444310314444330431313140133444310, 0, 1, 4, 4,
    [0x00047016528, 0x11608254617, 0x21047036528, 0x30170164582, 0x41554812076, 0x50175014682,
    0x60007451628, 0x70100015082, 0x81006734128, 0x90400084210, 0xa1030176428, 0xb0678642510,
    0xc0305128476], [0, 1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 7, 7, 8, 1, 3, 4, 5, 7, 7, 7, 7, 9, 9, 0, 1,
    10, 3, 4, 5, 10, 11, 12]⟩,
   ⟨8, 0o444333440324332430331414230413334340141331110433343440142131310, 0, 1, 4, 4,
    [0x70100005187, 0xd1067041238, 0xe0046015278, 0x90400087210, 0xf0271205846, 0x101447281506,
    0x110112640587, 0x21026134578, 0x120045312678, 0x130527854610, 0x140371058246, 0x150134162087,
    0x161628764301], [0, 1, 0, 2, 3, 4, 5, 6, 0, 0, 7, 8, 9, 10, 0, 0, 11, 5, 6, 0, 0, 9, 10, 0,
    0, 4, 5, 6, 12, 12, 9, 10]⟩,
   ⟨8, 0o433141440343213330413243440344313130134423410331124330143434310, 0, 1, 4, 4,
    [0x170131704682, 0x81002673148, 0x180071305248, 0x191445283016, 0x1a1160231584, 0x90400083410,
    0x21036072548, 0x1b1245026837, 0x120025703648, 0xa1070162348, 0x1c1016073248, 0x1d0103261784,
    0x1e0131257084, 0x1f0501834562], [0, 1, 2, 3, 3, 2, 0, 1, 4, 5, 5, 6, 7, 8, 9, 10, 11, 12, 13,
    13, 12]⟩,
   ⟨7, 0o133144010142340310441303440143012410340431430304433430, 0, 1, 3, 2, [0x200410572346,
    0x210443175260, 0x221150461273, 0x231775013462, 0x240334027156, 0x250617430562,
    0x260410674532, 0x271607135264], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨8, 0o331114330442332340344341430434112440333134330424334340132413210, 0, 1, 4, 4,
    [0x280064107358, 0x290785271306, 0x150143167085, 0x180040712358, 0x21076143258,
    0x1b1252136874, 0x2a1658623710, 0x2b1415782063, 0x2c0012307658, 0x120032417658, 0x90400085710,
    0x161678563401], [0, 1, 2, 1, 3, 1, 4, 5, 6, 7, 6, 7, 6, 7, 0, 2, 8, 9, 10, 11]⟩]

/-- The networks of the lemmas of part 2566 are well formed and occur in no representation. -/
theorem dead2566 : ∀ p ∈ lemmas2566.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas162.map (fun l => (l.n, l.code)),
       lemmas205.map (fun l => (l.n, l.code)),
       lemmas226.map (fun l => (l.n, l.code)),
       lemmas465.map (fun l => (l.n, l.code)),
       lemmas485.map (fun l => (l.n, l.code)),
       lemmas575.map (fun l => (l.n, l.code)),
       lemmas933.map (fun l => (l.n, l.code)),
       lemmas966.map (fun l => (l.n, l.code)),
       lemmas968.map (fun l => (l.n, l.code)),
       lemmas1415.map (fun l => (l.n, l.code)),
       lemmas1470.map (fun l => (l.n, l.code)),
       lemmas1697.map (fun l => (l.n, l.code)),
       lemmas1701.map (fun l => (l.n, l.code)),
       lemmas1871.map (fun l => (l.n, l.code)),
       lemmas1879.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1990.map (fun l => (l.n, l.code)),
       lemmas2284.map (fun l => (l.n, l.code)),
       lemmas2334.map (fun l => (l.n, l.code)),
       lemmas2344.map (fun l => (l.n, l.code)),
       lemmas2431.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2501.map (fun l => (l.n, l.code)),
       lemmas2539.map (fun l => (l.n, l.code)),
       lemmas2541.map (fun l => (l.n, l.code)),
       lemmas2542.map (fun l => (l.n, l.code)),
       lemmas2543.map (fun l => (l.n, l.code)),
       lemmas2557.map (fun l => (l.n, l.code)),
       lemmas2558.map (fun l => (l.n, l.code)),
       lemmas2559.map (fun l => (l.n, l.code)),
       lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2563.map (fun l => (l.n, l.code)),
       lemmas2564.map (fun l => (l.n, l.code)),
       lemmas2565.map (fun l => (l.n, l.code))])
    (refs :=
      [(32, 4), (16, 2), (33, 0), (24, 28), (13, 16), (1, 9), (7, 14), (15, 5), (28, 31), (21, 0),
       (4, 9), (20, 18), (19, 1), (22, 7), (30, 22), (23, 9), (17, 0), (2, 24), (26, 12), (8, 10),
       (13, 17), (14, 19), (0, 14), (30, 23), (6, 15), (12, 0), (1, 10), (27, 19), (25, 16),
       (24, 29), (6, 16), (9, 1), (32, 0), (32, 10), (33, 3), (18, 2), (31, 8), (27, 11), (32, 1),
       (32, 2), (29, 3), (11, 29), (5, 15), (10, 26), (3, 7)])
    (imports :=
      [(8, 0o343113330312341430134343110314412330341134130413434440131441110),
       (8, 0o343341430114133410343333130141434410144413410421331440143344210),
       (8, 0o431114440432431340343431330344112430434143440314344330141314110),
       (8, 0o312331430134443110331442330134434310133341310141444310143443410),
       (8, 0o111334410444341140313331430311434130433333140444431340241343420),
       (8, 0o331321430411324340143431110334431430133233310141244310144343410),
       (8, 0o344133430331241430131334310134211310344321330433434440141324310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o443314340231431420341313330114231410444141140334334430131124310),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o313314430144343110144333410243134420134134410444433340143314410),
       (8, 0o123431310413344240143333110313443430443333140141433410134343410),
       (8, 0o413443340143133110443133440334443430144413310313314430233344120),
       (8, 0o322443130334444230414132340413344140333444130113413310214333120),
       (8, 0o233314420233344320113443310443433140143133410314443430344443130),
       (8, 0o334414430414433340313134130143244110133143410114313310243323120),
       (8, 0o311444230414333140431441140313344330314431130144343110223434420),
       (8, 0o433144340313133330223143120331413230144413310244311420133444410),
       (8, 0o343124330341342430414313440433411140333234330414433340132143110),
       (8, 0o331134330144434310141441410334114430233341320324344330134413210),
       (8, 0o344134430144433410143324410113314410344343130134333410243234320),
       (8, 0o444112340321314430341434230321411430333131230442141340134343410),
       (8, 0o444114340114433410334344130232414320344144330134332410133444310),
       (8, 0o314333130114143110434144140334334330414314340123414110113434210),
       (8, 0o114343310312344130411334140433432140341431330413433440134341110),
       (8, 0o331443330411324340114421110433341140344434330143243410134234410),
       (8, 0o424141340431334240144134310414411440233434120231314320134343310),
       (8, 0o343314430344114430443333440241334420143113410444131440144333410),
       (8, 0o111443310434231140334431330134144310144424310333344430131314310),
       (8, 0o433144340133133310234443320141413310144414410234341420133444310),
       (8, 0o311143330321144130343441230341411430433413440433441340134443310),
       (8, 0o144343310434213440311444330313134130444421140333143430233414320),
       (8, 0o332341430434334340324112330141434210141434410431311440344141330),
       (8, 0o411143340414133140233431120331314330214413320143341110433334440),
       (8, 0o311424330434344140413131340313444130423233140414413240134343110),
       (8, 0o142133410343112430444332440313413430341314130433133440142341310),
       (8, 0o431144340344113330433441440332114330231413320344142330133411410),
       (8, 0o214334320413343140431344140343133330444331440124433410133414210),
       (8, 0o342134330433434440131312310134313310144341310424334440134134210),
       (8, 0o444333440234431420344314330314334430211344120133334110441131340),
       (8, 0o432324140411431340143342110334431430133243310414334340111443110),
       (8, 0o113414410433444140143233310413343440313143130324423130244333220),
       (8, 0o133344310113433310424423140413233240144444110344343430133224410),
       (8, 0o433314440413333340414413140133333110244134320244343420243134420),
       (8, 0o431433440321342330312411230324441130333332230413444340142143110)])
    (CycleCode.dead_cons dead162 <|
      CycleCode.dead_cons dead205 <|
      CycleCode.dead_cons dead226 <|
      CycleCode.dead_cons dead465 <|
      CycleCode.dead_cons dead485 <|
      CycleCode.dead_cons dead575 <|
      CycleCode.dead_cons dead933 <|
      CycleCode.dead_cons dead966 <|
      CycleCode.dead_cons dead968 <|
      CycleCode.dead_cons dead1415 <|
      CycleCode.dead_cons dead1470 <|
      CycleCode.dead_cons dead1697 <|
      CycleCode.dead_cons dead1701 <|
      CycleCode.dead_cons dead1871 <|
      CycleCode.dead_cons dead1879 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1990 <|
      CycleCode.dead_cons dead2284 <|
      CycleCode.dead_cons dead2334 <|
      CycleCode.dead_cons dead2344 <|
      CycleCode.dead_cons dead2431 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2501 <|
      CycleCode.dead_cons dead2539 <|
      CycleCode.dead_cons dead2541 <|
      CycleCode.dead_cons dead2542 <|
      CycleCode.dead_cons dead2543 <|
      CycleCode.dead_cons dead2557 <|
      CycleCode.dead_cons dead2558 <|
      CycleCode.dead_cons dead2559 <|
      CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2563 <|
      CycleCode.dead_cons dead2564 <|
      CycleCode.dead_cons dead2565 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
