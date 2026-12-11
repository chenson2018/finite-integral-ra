/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part221
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part387
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part604
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part770
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1048
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1066
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1067
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1137
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1163
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1285
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1438
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1457
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1660
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1678
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1728
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1765
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1786
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1789
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1821
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1828
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1829
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1829. -/
def lemmas1829 : List CycleCode.ChunkLemma :=
  [⟨8, 0o141243310334433430413111340414424140133443110143314310233143420, 0, 1, 2, 3,
    [0x00567820354, 0x10112045786, 0x20101754286, 0x30576824301, 0x40020574618, 0x51057012468,
    0x61151760284, 0x71101452386, 0x81367028345, 0x91567843210, 0xa1052104768, 0xb1235047826,
    0xc0534876520, 0xd1608327654], [0, 1, 2, 3, 4, 5, 6, 2, 7, 8, 4, 9, 10, 11, 12, 13]⟩,
   ⟨8, 0o441433440213431420311131130443443140343341430413313440141343110, 0, 1, 3, 3,
    [0xe1110537284, 0xf1014205738, 0x101001542738, 0x110072351048], [0, 1, 1, 1, 2, 2, 3]⟩,
   ⟨8, 0o431344340314213330411141140334334130434421340314114330133434110, 0, 1, 4, 4,
    [0xe0110537284, 0xf0014205738, 0x111072351048, 0x100001542738], [0, 1, 1, 2, 3, 3]⟩,
   ⟨8, 0o114321410433134140341314330124333410143211210421334440144133210, 0, 1, 4, 4,
    [0x121303428715, 0x130628750413, 0xe0110763584, 0x111035671048, 0x141157631084], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o431443440341343330414411440313441130113434110313443130143143110, 0, 1, 3, 3,
    [0xf1014503768, 0x101001345768, 0xe1110367584, 0x110075631048], [0, 1, 2, 3, 0, 0, 1]⟩,
   ⟨8, 0o343414330113434410331243130433443340113141310414323140134443110, 0, 1, 4, 4,
    [0xe0101274386, 0x111043720168, 0xf0006312478, 0x100010263478], [0, 1, 2, 2, 3]⟩,
   ⟨8, 0o133343410342114330114433410434332140324414330313144230144334110, 0, 1, 4, 4,
    [0xe0110675284, 0x111052761048, 0x141126751084], [0, 0, 1, 1, 2]⟩,
   ⟨8, 0o214434320441223140344434430311441430134324110314241330133344110, 0, 1, 3, 3,
    [0xe1101235487, 0x110054320178, 0xf1007412538], [0, 1, 2]⟩,
   ⟨8, 0o114433310434433140123434310314144230141343110143344410133311410, 0, 1, 2, 3,
    [0x151571826430, 0x161404683271, 0x170170264183, 0x181120137685], [0, 1, 2, 2, 3]⟩,
   ⟨8, 0o313413130314344130114343110344444130131134410133434310114441310, 0, 1, 2, 4,
    [0x150541826370, 0x160403687241, 0x190648163270, 0x1a1130612785, 0x171140263187,
    0x1b1117630285], [0, 0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 1829 are well formed and occur in no representation. -/
theorem dead1829 : ∀ p ∈ lemmas1829.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas22.map (fun l => (l.n, l.code)),
       lemmas220.map (fun l => (l.n, l.code)),
       lemmas221.map (fun l => (l.n, l.code)),
       lemmas387.map (fun l => (l.n, l.code)),
       lemmas604.map (fun l => (l.n, l.code)),
       lemmas770.map (fun l => (l.n, l.code)),
       lemmas1048.map (fun l => (l.n, l.code)),
       lemmas1066.map (fun l => (l.n, l.code)),
       lemmas1067.map (fun l => (l.n, l.code)),
       lemmas1137.map (fun l => (l.n, l.code)),
       lemmas1163.map (fun l => (l.n, l.code)),
       lemmas1285.map (fun l => (l.n, l.code)),
       lemmas1438.map (fun l => (l.n, l.code)),
       lemmas1457.map (fun l => (l.n, l.code)),
       lemmas1660.map (fun l => (l.n, l.code)),
       lemmas1678.map (fun l => (l.n, l.code)),
       lemmas1728.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1765.map (fun l => (l.n, l.code)),
       lemmas1786.map (fun l => (l.n, l.code)),
       lemmas1789.map (fun l => (l.n, l.code)),
       lemmas1821.map (fun l => (l.n, l.code)),
       lemmas1828.map (fun l => (l.n, l.code))])
    (refs :=
      [(13, 22), (7, 31), (8, 0), (1, 30), (19, 4), (16, 22), (18, 6), (2, 3), (15, 27), (2, 4),
       (17, 30), (21, 1), (22, 0), (14, 9), (22, 1), (6, 17), (11, 8), (0, 5), (9, 29), (3, 10),
       (22, 3), (22, 2), (10, 4), (20, 12), (4, 30), (12, 21), (5, 17), (5, 18)])
    (imports :=
      [(8, 0o114343310243241120122144410413133240314422130143413110431414440),
       (8, 0o124133310413414240413234140414313140423343140213124220134333110),
       (8, 0o231442320314133330414211140432344140113414310242322120133133410),
       (8, 0o124123310243433220211234420114113110444241140333324430233314320),
       (8, 0o434141240134322310443124340113214410344433130311213430322224130),
       (8, 0o311434130443112140233421420134443310132313310414144340112242110),
       (8, 0o134141310442143340143214410432412440323413330211422220133143110),
       (8, 0o231342420311444330313141130412431140123443110232412220244443320),
       (8, 0o143134410432213440324313330211412220231324120314131330343141130),
       (8, 0o114334410212344120113424110313332130144333110134443410244234320),
       (8, 0o411334140131333110234441320344231330141334410124344410113421210),
       (8, 0o143221310133144410342343330111423410231212120321431330334441230),
       (8, 0o422411340113414210214422120144343110343144430311144430434233140),
       (8, 0o243441320232113420123133310334142230131413310441114340333311430),
       (8, 0o113434410443143140131243410341343330431311440134421310143431310),
       (8, 0o431143440334133330114411310434414140313414330313344130143143110),
       (8, 0o143134410143434410413133440313313130444343140314313430144334110),
       (8, 0o344341430314144430143414110133234410133413310431443340144123310),
       (8, 0o442331140111433410243342120223131420431343240111333310413411140),
       (8, 0o221224120344341230144131410133424410313234330414413140411343140),
       (8, 0o133413410141323310443143440344141430133133410343214330143413410),
       (8, 0o424133440414331240113324110311314130434333140413331340141234110),
       (8, 0o142134110414133440133142110122414310133313210414312340413443140),
       (8, 0o331432430431121340411211340331441130443311340342221430141143410),
       (8, 0o311432430114424110344431130333244430121344310132243210144321310),
       (8, 0o241343420411232440431311140433431340141421310133333410142141310),
       (8, 0o134134110314123330344144130143414410123314410414213240113443110),
       (8, 0o434113440431141340334144330114111310423114140233414220341413330)])
    (CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead220 <|
      CycleCode.dead_cons dead221 <|
      CycleCode.dead_cons dead387 <|
      CycleCode.dead_cons dead604 <|
      CycleCode.dead_cons dead770 <|
      CycleCode.dead_cons dead1048 <|
      CycleCode.dead_cons dead1066 <|
      CycleCode.dead_cons dead1067 <|
      CycleCode.dead_cons dead1137 <|
      CycleCode.dead_cons dead1163 <|
      CycleCode.dead_cons dead1285 <|
      CycleCode.dead_cons dead1438 <|
      CycleCode.dead_cons dead1457 <|
      CycleCode.dead_cons dead1660 <|
      CycleCode.dead_cons dead1678 <|
      CycleCode.dead_cons dead1728 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1765 <|
      CycleCode.dead_cons dead1786 <|
      CycleCode.dead_cons dead1789 <|
      CycleCode.dead_cons dead1821 <|
      CycleCode.dead_cons dead1828 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
