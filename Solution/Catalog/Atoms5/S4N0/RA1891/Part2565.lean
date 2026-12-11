/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part120
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part966
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1257
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1300
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1410
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1730
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1942
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2128
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2251
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2272
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2281
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2344
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2398
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2406
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2441
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2462
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2556
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2557
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2561
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2562
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2564
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2565
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2565. -/
def lemmas2565 : List CycleCode.ChunkLemma :=
  [⟨8, 0o431114440432431340343431330344112430434143440314344330141314110, 0, 1, 3, 3,
    [0x01400085310, 0x11462581037, 0x20506834571, 0x31783506417, 0x41781756340, 0x51783647015,
    0x61668150374, 0x70234576801, 0x81561825037, 0x91143716085, 0xa1247501836, 0xb1073602458,
    0xc1552814763, 0xd0130417285, 0xe1120746385, 0x01100004185, 0xf1781307245, 0x101100002185,
    0x110076205138, 0x121075321468], [0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 1, 4, 5, 0, 0, 0, 1, 6, 7,
    8, 9, 10, 11, 12, 13, 14, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 7, 16, 9, 10, 15, 15, 15, 15, 15,
    17, 17, 17, 18, 2, 3, 17, 17, 17, 19, 4, 5]⟩,
   ⟨8, 0o211121220431413140343331330414411440333243130441134340123343410, 0, 1, 2, 4,
    [0x131252364810, 0x140463285410, 0x151556843201, 0x161432485601, 0x171435684201,
    0x181212540836, 0x191780652431, 0x1a0431682405], [0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5,
    5, 6, 6, 6, 7, 7, 7]⟩,
   ⟨8, 0o434312340433413340311344330111433110424141140432131240133444310, 0, 1, 4, 4,
    [0x1b1174205386, 0x00100016082, 0x1c1100201586, 0x1d0678256103, 0x1e1574832516], [0, 1, 2, 2,
    3, 4]⟩,
   ⟨8, 0o311424330434344140413131340313444130423233140414413240134343110, 0, 1, 3, 3,
    [0x1c0000047168, 0x1f1150234786, 0x200317538064, 0x210463084725, 0x01400083620,
    0x221531806742, 0x100100051786, 0x230500810746, 0x1c0000174068, 0x241436485702], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 6]⟩]

/-- The networks of the lemmas of part 2565 are well formed and occur in no representation. -/
theorem dead2565 : ∀ p ∈ lemmas2565.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas120.map (fun l => (l.n, l.code)),
       lemmas963.map (fun l => (l.n, l.code)),
       lemmas966.map (fun l => (l.n, l.code)),
       lemmas1257.map (fun l => (l.n, l.code)),
       lemmas1300.map (fun l => (l.n, l.code)),
       lemmas1410.map (fun l => (l.n, l.code)),
       lemmas1730.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1942.map (fun l => (l.n, l.code)),
       lemmas2128.map (fun l => (l.n, l.code)),
       lemmas2201.map (fun l => (l.n, l.code)),
       lemmas2251.map (fun l => (l.n, l.code)),
       lemmas2272.map (fun l => (l.n, l.code)),
       lemmas2281.map (fun l => (l.n, l.code)),
       lemmas2344.map (fun l => (l.n, l.code)),
       lemmas2398.map (fun l => (l.n, l.code)),
       lemmas2406.map (fun l => (l.n, l.code)),
       lemmas2441.map (fun l => (l.n, l.code)),
       lemmas2462.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2517.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2556.map (fun l => (l.n, l.code)),
       lemmas2557.map (fun l => (l.n, l.code)),
       lemmas2561.map (fun l => (l.n, l.code)),
       lemmas2562.map (fun l => (l.n, l.code)),
       lemmas2564.map (fun l => (l.n, l.code))])
    (refs :=
      [(19, 0), (17, 17), (12, 5), (13, 26), (20, 5), (26, 3), (21, 6), (11, 8), (23, 18), (9, 2),
       (6, 31), (2, 5), (14, 1), (0, 22), (2, 7), (16, 18), (7, 5), (15, 18), (10, 4), (5, 30),
       (3, 6), (3, 7), (4, 31), (1, 17), (26, 5), (26, 6), (1, 18), (24, 11), (21, 0), (18, 17),
       (26, 7), (8, 9), (25, 13), (25, 2), (23, 11), (22, 0), (26, 1)])
    (imports :=
      [(5, 0o114400010334000130430004340100044310),
       (8, 0o331412330414131340334341130441444340143114410332331430131443310),
       (8, 0o134134110123443310114434210341313130314344430344441130413334440),
       (8, 0o134214310332441330434344340111322310443144140314431430331433130),
       (8, 0o433114440334431330431133340334414330241141320434314440141341310),
       (8, 0o124344310241343220431434440113431310334431130144443310333344430),
       (8, 0o143123410434133440314333330434414140331214330143334310143341410),
       (8, 0o341244330313114430341341130434423440113411310334134130134443310),
       (8, 0o413312340443143140114333410413133140434114140332433330133314310),
       (8, 0o413411440142333110333343430414342340123133110441334240143433410),
       (8, 0o141314410433413440431331340143133310444141440334133430243314320),
       (8, 0o133114410233433320134313310114413310341144130444334440143141410),
       (8, 0o413443340143133110443133440334443430144413310313314430233344120),
       (8, 0o433144440114133310414333140433414140143414310134333410143343310),
       (8, 0o113331410311344130131443110444431340233331420331444330144443310),
       (8, 0o434321140413433340313434130311433130114243110341341130413344440),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o414341340414321140133444110314334330444433140331244430131434310),
       (8, 0o411313440343433130344211430433333440344144330443323440143134410),
       (8, 0o433414440431133340131443310421441340233111220324341330143443210),
       (8, 0o143431310314433430131443110124244310333341230441344340133423410),
       (8, 0o344344430441341440211234420313331130444431140334423430141334310),
       (8, 0o431314440124333310144331210122334410344134230414332440143334110),
       (8, 0o311344430314444130243411120222334420133443210334442330144133310),
       (8, 0o343134130413243440441333140313413430244321120414433440113344110),
       (8, 0o221214320443341240334111430443423340143134410334413430431143340),
       (8, 0o313343430144413110143343410212334420143443110433132440343433330),
       (8, 0o314443330134124110413134340333444130143413310143213410134343410),
       (6, 0o431430040133400310431001340430043340100341310),
       (8, 0o113423310333441130144343310434143440133244310123434310431413240),
       (8, 0o334142330211414320144344110312411430133444110432132340134443310),
       (8, 0o441312340143443410312141430431333140134142310342411330133434410),
       (8, 0o412314340141331110123442410134331210344133330444344440331434430),
       (8, 0o444333440313441430343134130441233440114343410213411120341324130),
       (8, 0o214334320413343140431344140343133330444331440124433410133414210),
       (6, 0o334130030143400310344004430130013410300344330),
       (8, 0o342134330433434440131312310134313310144341310424334440134134210)])
    (CycleCode.dead_cons dead120 <|
      CycleCode.dead_cons dead963 <|
      CycleCode.dead_cons dead966 <|
      CycleCode.dead_cons dead1257 <|
      CycleCode.dead_cons dead1300 <|
      CycleCode.dead_cons dead1410 <|
      CycleCode.dead_cons dead1730 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1942 <|
      CycleCode.dead_cons dead2128 <|
      CycleCode.dead_cons dead2201 <|
      CycleCode.dead_cons dead2251 <|
      CycleCode.dead_cons dead2272 <|
      CycleCode.dead_cons dead2281 <|
      CycleCode.dead_cons dead2344 <|
      CycleCode.dead_cons dead2398 <|
      CycleCode.dead_cons dead2406 <|
      CycleCode.dead_cons dead2441 <|
      CycleCode.dead_cons dead2462 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2517 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2556 <|
      CycleCode.dead_cons dead2557 <|
      CycleCode.dead_cons dead2561 <|
      CycleCode.dead_cons dead2562 <|
      CycleCode.dead_cons dead2564 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
