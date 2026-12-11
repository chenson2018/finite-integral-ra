/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part330
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part897
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part986
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1004
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1156
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1849
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1958
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1959
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2177
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2342
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2344
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2348
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2464
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2493
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2543
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2556
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2557
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2559
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2562
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2565
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2566
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2567
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2567. -/
def lemmas2567 : List CycleCode.ChunkLemma :=
  [⟨8, 0o432443140343343330314442430143343110142434410313443430113432110, 0, 1, 4, 3,
    [0x00100654081, 0x10576853410, 0x21342638501, 0x30100410685, 0x41035062148, 0x51174235186,
    0x61017245368, 0x70678546310, 0x81562815374, 0x91547862315, 0xa1452683410, 0xb1001625748,
    0xc1785734601, 0xd0005716248, 0xe0170631584], [0, 0, 1, 2, 2, 3, 3, 4, 4, 5, 6, 7, 8, 9, 0, 0,
    1, 10, 10, 7, 0, 0, 1, 11, 12, 3, 3, 13, 14]⟩,
   ⟨8, 0o434132340433341340314344330444313140214334420312434130131434110, 0, 1, 3, 3,
    [0xf1400084510, 0x101007561248, 0x50171206485, 0x60047216058, 0x110200053860, 0x120105436087,
    0x110100031584, 0x130012650748, 0x140167240185, 0x150007461258], [0, 0, 0, 0, 1, 2, 3, 4, 4,
    5, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 8, 9, 5, 0, 0, 0, 6, 6, 0, 0, 0]⟩,
   ⟨8, 0o114433310441433140322434430134441210113342310413344140133343110, 0, 1, 4, 3,
    [0x01100564180, 0x161100017684, 0x170121650784, 0xf1100010387, 0x181608207514, 0x190037052148,
    0xf0100001284, 0x1a0507864520], [0, 1, 2, 3, 1, 4, 4, 0, 1, 5, 3, 1, 6, 7]⟩,
   ⟨8, 0o344312330434431440333434330414134340234143120122344310131314210, 0, 1, 3, 3,
    [0xf1400085310, 0x90517836054, 0x101007341658, 0x130016430758, 0x1b1256317804, 0x1c1787316504,
    0x50171604583, 0x60057614038, 0x1d0064517038, 0x1e0535862104], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 2, 3, 4, 5, 0, 0, 0, 6, 7, 0, 0, 8, 0, 0, 0, 9, 9]⟩,
   ⟨8, 0o443313440343131430341413430414333440223111120323344230141133210, 0, 1, 3, 3,
    [0x1f1235604827, 0xf1400084710, 0x101003751648, 0x130016570348, 0x1b1246713805,
    0x1c1783716405, 0xf1100006583, 0x50131605487, 0x200648752310, 0x140153640187, 0x1d0065413078,
    0x211141375086, 0x221013546078, 0x230784375620, 0x80576845031, 0x60043615078, 0x150003451678,
    0x90513876045], [0, 1, 2, 1, 3, 1, 1, 4, 1, 5, 6, 1, 1, 7, 8, 9, 8, 10, 11, 12, 13, 14, 1, 1,
    1, 15, 16, 17]⟩,
   ⟨8, 0o223144320433141240132223310414413340233412120334424330131243310, 0, 1, 4, 3,
    [0x111200037810, 0x240300178042, 0x251781506724, 0xf1200037810, 0x181608603714,
    0x260783167045], [0, 0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 2567 are well formed and occur in no representation. -/
theorem dead2567 : ∀ p ∈ lemmas2567.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas226.map (fun l => (l.n, l.code)),
       lemmas330.map (fun l => (l.n, l.code)),
       lemmas897.map (fun l => (l.n, l.code)),
       lemmas986.map (fun l => (l.n, l.code)),
       lemmas1004.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1156.map (fun l => (l.n, l.code)),
       lemmas1849.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1958.map (fun l => (l.n, l.code)),
       lemmas1959.map (fun l => (l.n, l.code)),
       lemmas2177.map (fun l => (l.n, l.code)),
       lemmas2201.map (fun l => (l.n, l.code)),
       lemmas2342.map (fun l => (l.n, l.code)),
       lemmas2344.map (fun l => (l.n, l.code)),
       lemmas2348.map (fun l => (l.n, l.code)),
       lemmas2378.map (fun l => (l.n, l.code)),
       lemmas2464.map (fun l => (l.n, l.code)),
       lemmas2493.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2543.map (fun l => (l.n, l.code)),
       lemmas2556.map (fun l => (l.n, l.code)),
       lemmas2557.map (fun l => (l.n, l.code)),
       lemmas2559.map (fun l => (l.n, l.code)),
       lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2562.map (fun l => (l.n, l.code)),
       lemmas2565.map (fun l => (l.n, l.code)),
       lemmas2566.map (fun l => (l.n, l.code))])
    (refs :=
      [(20, 0), (1, 27), (2, 30), (23, 0), (9, 1), (29, 0), (29, 1), (0, 21), (14, 1), (26, 22),
       (3, 4), (11, 16), (4, 21), (12, 4), (10, 4), (8, 5), (28, 0), (19, 0), (27, 0), (22, 12),
       (29, 2), (29, 4), (5, 16), (7, 16), (29, 3), (6, 29), (16, 19), (24, 19), (25, 4),
       (26, 21), (15, 16), (26, 8), (24, 20), (17, 27), (26, 24), (18, 10), (21, 0), (13, 6),
       (26, 25)])
    (imports :=
      [(6, 0o343140030341400430313003430410011140300443130),
       (8, 0o413423140333443130141343310134443410142241310333434430113442310),
       (8, 0o331144430411314340434431140312311330134434110334142330144334310),
       (6, 0o334130030143400310344004430130013410300344330),
       (8, 0o124131310343344230411434440433313140431331340441443340134331410),
       (8, 0o233441320314433330134143110133444310314444330431313140133444310),
       (8, 0o444333440324332430331414230413334340141331110433343440142131310),
       (8, 0o132443110143434310331442430413343340343441130423343440114433210),
       (8, 0o413443340143133110443133440334443430144413310313314430233344120),
       (8, 0o233314420233344320113443310443433140143133410314443430344443130),
       (8, 0o341143330421341440143341210334311430132433310443434340131432410),
       (8, 0o141314310343444430443331440333333430441143340214433420134331110),
       (8, 0o123133410414433240323143130142314210344343430433312440143434310),
       (8, 0o411313440343433130344211430433333440344144330443323440143134410),
       (8, 0o144332210321443430343444230414131440433343140332444330123413310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o431114440432431340343431330344112430434143440314344330141314110),
       (5, 0o114400010334000130430004340100044310),
       (7, 0o314443030433440140343104330114043410330443130103414310),
       (8, 0o343124330341342430414313440433411140333234330414433340132143110),
       (8, 0o433141440343213330413243440344313130134423410331124330143434310),
       (8, 0o331114330442332340344341430434112440333134330424334340132413210),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o442131340341334430431142440313311330344331130441313440134434410),
       (7, 0o133144010142340310441303440143012410340431430304433430),
       (8, 0o432111340313344330311442130243313120433131440431443340134433310),
       (7, 0o414133040131440110444304340334011430230344320103434310),
       (8, 0o343314430344114430443333440241334420143113410444131440144333410),
       (8, 0o134214410424343340434334240431324340314134330444431140143334410),
       (8, 0o343314130344143430443343440213334420331113130434433340113431310),
       (8, 0o314234430443433140133344410431323340121343310144331210143431410),
       (8, 0o344312430414413440132134110442334340314142430132112110143334310),
       (8, 0o433144340412133340413343140144112110232413420234334320133412310),
       (8, 0o334443330243144320434144440333343330144414310413413440134434110),
       (8, 0o233414420334441330441343340344344430132141410344434330141432410),
       (8, 0o414322340433413140343234330441433440311243430112121110233341120),
       (6, 0o431430040133400310431001340430043340100341310),
       (8, 0o413331440213343120232213120144333310214332420341424130143134410),
       (8, 0o434143140331343330441424340213411420332431130423443340113242210)])
    (CycleCode.dead_cons dead226 <|
      CycleCode.dead_cons dead330 <|
      CycleCode.dead_cons dead897 <|
      CycleCode.dead_cons dead986 <|
      CycleCode.dead_cons dead1004 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1156 <|
      CycleCode.dead_cons dead1849 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1958 <|
      CycleCode.dead_cons dead1959 <|
      CycleCode.dead_cons dead2177 <|
      CycleCode.dead_cons dead2201 <|
      CycleCode.dead_cons dead2342 <|
      CycleCode.dead_cons dead2344 <|
      CycleCode.dead_cons dead2348 <|
      CycleCode.dead_cons dead2378 <|
      CycleCode.dead_cons dead2464 <|
      CycleCode.dead_cons dead2493 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2543 <|
      CycleCode.dead_cons dead2556 <|
      CycleCode.dead_cons dead2557 <|
      CycleCode.dead_cons dead2559 <|
      CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2562 <|
      CycleCode.dead_cons dead2565 <|
      CycleCode.dead_cons dead2566 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
