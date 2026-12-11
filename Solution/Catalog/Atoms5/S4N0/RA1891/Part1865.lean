/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part28
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part212
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part223
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part262
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part341
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part389
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part406
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part497
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part708
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part893
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1033
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1103
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1346
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1467
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1494
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1539
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1546
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1562
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1575
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1630
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1642
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1672
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1726
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1728
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1833
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1836
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1837
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1840
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1841
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1842
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1843
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1846
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1848
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1853
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1865
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1865. -/
def lemmas1865 : List CycleCode.ChunkLemma :=
  [⟨8, 0o412334440144433110143432410314134430133343110344344330143313410, 0, 1, 2, 3,
    [0x01576852301, 0x10668527301, 0x20526853701, 0x30457283610, 0x40537826510, 0x50658671023,
    0x61553821760], [0, 1, 0, 0, 1, 2, 3, 4, 5, 2, 6, 2, 3, 4, 5]⟩,
   ⟨8, 0o334144330441134340341414430321111430232411220344341330334112430, 0, 1, 4, 4,
    [0x70153012687], [0, 0]⟩,
   ⟨8, 0o314314330412134140412334140423332140114112210234333120134334310, 0, 1, 4, 4,
    [0x80126417085, 0x90250371846], [0, 0, 1, 0]⟩,
   ⟨8, 0o131443110344114330434441440113344310343414130323143430114433210, 0, 1, 4, 2,
    [0xa1784375061, 0xb1001564738, 0xc0234075861, 0xd0502854316, 0xe1124506183], [0, 1, 2, 3, 3,
    3, 4, 0, 1]⟩,
   ⟨8, 0o144323410414413440331314130414334340113241110243134120443133440, 0, 1, 3, 3,
    [0xf1073561408, 0x100243167850, 0x111648361705, 0x121365048731, 0x130668431705,
    0x141407685413], [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o334143330134424310413444340313314130142443110433243440134432310, 0, 1, 3, 2,
    [0x151784273510, 0x161575832401, 0x170787543210, 0x180274325810], [0, 1, 2, 3]⟩,
   ⟨8, 0o313244430313434130144433110134423410121444310334344230144341310, 0, 1, 2, 3,
    [0x190301268457, 0x1a0504862175, 0x1b0780573216, 0x1c0100130487], [0, 1, 2, 3, 3, 3]⟩,
   ⟨8, 0o114313410333444130143144310143333410443143440333413430144433310, 0, 1, 3, 2,
    [0x01562873410, 0x20532874610, 0x30476384201, 0x40546832701, 0x61574830621, 0x50678260134],
    [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o323214430142413210112243410234122120141142310344124430143411410, 0, 1, 3, 3,
    [0x1d0510864372, 0x1e0628176340, 0x1f0272340816], [0, 1, 2]⟩,
   ⟨8, 0o334111430141433310433434440133311310242143320441343440143332410, 0, 1, 3, 2,
    [0x201782635410, 0x210427683410, 0x220787465201, 0x231356238410], [0, 1, 2, 3, 3]⟩,
   ⟨8, 0o434331340331434330124244310341331230414344440111321110434434140, 0, 1, 2, 1,
    [0x240000247318, 0x251343678502, 0x261678635420], [0, 0, 0, 0, 1, 2]⟩,
   ⟨8, 0o312443130313444130424432140212343220143444110333442430114333310, 0, 1, 4, 2,
    [0x271365728031, 0x280202013864], [0, 1, 1, 1]⟩]

/-- The networks of the lemmas of part 1865 are well formed and occur in no representation. -/
theorem dead1865 : ∀ p ∈ lemmas1865.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas28.map (fun l => (l.n, l.code)),
       lemmas212.map (fun l => (l.n, l.code)),
       lemmas223.map (fun l => (l.n, l.code)),
       lemmas262.map (fun l => (l.n, l.code)),
       lemmas341.map (fun l => (l.n, l.code)),
       lemmas389.map (fun l => (l.n, l.code)),
       lemmas406.map (fun l => (l.n, l.code)),
       lemmas497.map (fun l => (l.n, l.code)),
       lemmas708.map (fun l => (l.n, l.code)),
       lemmas893.map (fun l => (l.n, l.code)),
       lemmas1033.map (fun l => (l.n, l.code)),
       lemmas1103.map (fun l => (l.n, l.code)),
       lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1346.map (fun l => (l.n, l.code)),
       lemmas1426.map (fun l => (l.n, l.code)),
       lemmas1467.map (fun l => (l.n, l.code)),
       lemmas1494.map (fun l => (l.n, l.code)),
       lemmas1539.map (fun l => (l.n, l.code)),
       lemmas1546.map (fun l => (l.n, l.code)),
       lemmas1562.map (fun l => (l.n, l.code)),
       lemmas1575.map (fun l => (l.n, l.code)),
       lemmas1630.map (fun l => (l.n, l.code)),
       lemmas1642.map (fun l => (l.n, l.code)),
       lemmas1672.map (fun l => (l.n, l.code)),
       lemmas1726.map (fun l => (l.n, l.code)),
       lemmas1728.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1833.map (fun l => (l.n, l.code)),
       lemmas1836.map (fun l => (l.n, l.code)),
       lemmas1837.map (fun l => (l.n, l.code)),
       lemmas1840.map (fun l => (l.n, l.code)),
       lemmas1841.map (fun l => (l.n, l.code)),
       lemmas1842.map (fun l => (l.n, l.code)),
       lemmas1843.map (fun l => (l.n, l.code)),
       lemmas1846.map (fun l => (l.n, l.code)),
       lemmas1848.map (fun l => (l.n, l.code)),
       lemmas1853.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 26), (14, 23), (3, 18), (20, 7), (13, 24), (19, 27), (31, 27), (35, 30), (29, 0),
       (25, 15), (21, 30), (8, 17), (16, 9), (24, 21), (27, 7), (17, 8), (5, 16), (18, 28),
       (5, 23), (4, 7), (28, 31), (23, 27), (0, 12), (7, 26), (33, 5), (36, 7), (30, 16), (6, 29),
       (26, 6), (11, 28), (28, 15), (15, 0), (9, 21), (2, 0), (22, 11), (35, 22), (12, 15),
       (34, 10), (34, 11), (32, 8), (10, 0)])
    (imports :=
      [(8, 0o311443330113344110421241140434343240134431310443424340134434410),
       (8, 0o214443320321123130314344230314341130344414130333234430133434310),
       (8, 0o443134340114433410311233130413414140333341130444323340133343410),
       (8, 0o133414310343444330414343440113243110433144140334433330134423310),
       (8, 0o311443330134144110423321340433444240133413310433433340134243310),
       (8, 0o311433430243241120433441440443343340133323410433443340141433310),
       (8, 0o314311430114434110343224130443334440341143430331323430444231340),
       (8, 0o414143340232141120344434330334412430114414310333444130131344310),
       (8, 0o122134210133434210343142330414313440311343130434314140424431340),
       (8, 0o311314430431434140312421330434331140433142340414344340144233110),
       (8, 0o411134240113434110344331130411413440343344130314331430124343110),
       (8, 0o133414310314432330434413140313444330114144110324343130132144210),
       (8, 0o134314410314343330144414110331334430134134310324441330143134210),
       (8, 0o244331420141331410134234410434331340134334310441324340141334410),
       (8, 0o132142410343441330343142430313413430113443110232413120141443310),
       (8, 0o431433140431341340344111330114341410334334130413414340411134140),
       (8, 0o441413340143133410133341410144343310144113410233334420133434310),
       (8, 0o331334430134141310314441330114334110434314140334444330141434310),
       (8, 0o341313130141344410443431440133331410124133310443443240114334410),
       (8, 0o414113440123132110444334240133313410343114330443333440142333410),
       (8, 0o344143430113344410331134130134213310444431340333414430144324310),
       (8, 0o211232420134344110314341330144424110132334410332434330144442310),
       (8, 0o411334440114333110221421120142334210143331410444342440143233410),
       (8, 0o141242310341433430413441440313321130142443110432343440133432310),
       (8, 0o414313340314233130112424110344334130444122440233344420133234310),
       (8, 0o134243410333444330413444340113323110414443140133443110144434310),
       (8, 0o424314340113431210213134120433333140344143330444313440131334410),
       (8, 0o231313420341314330144431410244331420123134410343144230344333430),
       (6, 0o214340020113200110424004140430033240100424310),
       (8, 0o131444310331144330113311310423441140233413220214433320134143110),
       (8, 0o131413410332313330414411340323442130243134220213143420143143110),
       (8, 0o123414310134434210214423320144444110313144430324344130134243210),
       (8, 0o122112410324433230113442210413214140334143130442343340143424410),
       (8, 0o141234410331414430114331310212321120142344110334132430144332310),
       (8, 0o312213230433141140443332340143323410334113430443433340121334410),
       (8, 0o144133410312344430234334120213212320124334110443433240144324410),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o443414340142233410314333430444442140123124410334334230133343310),
       (8, 0o434434440122432310144334210243342420133344410344333330142333410),
       (8, 0o443134340131423410321343330141411210332341430414231340333442130),
       (7, 0o331341030134430310424201340132034210130444310101322310)])
    (CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead212 <|
      CycleCode.dead_cons dead223 <|
      CycleCode.dead_cons dead262 <|
      CycleCode.dead_cons dead341 <|
      CycleCode.dead_cons dead389 <|
      CycleCode.dead_cons dead406 <|
      CycleCode.dead_cons dead497 <|
      CycleCode.dead_cons dead708 <|
      CycleCode.dead_cons dead893 <|
      CycleCode.dead_cons dead1033 <|
      CycleCode.dead_cons dead1103 <|
      CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1346 <|
      CycleCode.dead_cons dead1426 <|
      CycleCode.dead_cons dead1467 <|
      CycleCode.dead_cons dead1494 <|
      CycleCode.dead_cons dead1539 <|
      CycleCode.dead_cons dead1546 <|
      CycleCode.dead_cons dead1562 <|
      CycleCode.dead_cons dead1575 <|
      CycleCode.dead_cons dead1630 <|
      CycleCode.dead_cons dead1642 <|
      CycleCode.dead_cons dead1672 <|
      CycleCode.dead_cons dead1726 <|
      CycleCode.dead_cons dead1728 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1833 <|
      CycleCode.dead_cons dead1836 <|
      CycleCode.dead_cons dead1837 <|
      CycleCode.dead_cons dead1840 <|
      CycleCode.dead_cons dead1841 <|
      CycleCode.dead_cons dead1842 <|
      CycleCode.dead_cons dead1843 <|
      CycleCode.dead_cons dead1846 <|
      CycleCode.dead_cons dead1848 <|
      CycleCode.dead_cons dead1853 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
