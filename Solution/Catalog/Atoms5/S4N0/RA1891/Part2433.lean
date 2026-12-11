/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part297
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1233
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1245
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1412
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1897
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1946
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1958
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1959
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1995
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2070
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2125
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2225
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2271
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2282
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2315
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2316
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2333
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2366
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2398
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2425
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2433
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2433. -/
def lemmas2433 : List CycleCode.ChunkLemma :=
  [⟨8, 0o343412430141423410334113430432441340142144310232212420243142320, 0, 1, 4, 4,
    [0x00786403215, 0x10423486751, 0x21172641085, 0x31201645823, 0x40300078250], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o311224130341341130434341440133321310443234340114433410411433140, 0, 1, 1, 3,
    [0x50242150863, 0x60787643512, 0x70003625148, 0x80173162584, 0x91021763548, 0xa0015236748,
    0xb0037461528, 0xc0115673284, 0xd0200426831], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8]⟩,
   ⟨8, 0o433141340433344340143313310414413440433433140131434310234143320, 0, 1, 4, 2,
    [0xe0334628571, 0xf0051432678, 0x101017520638, 0x111367538420, 0x120400683724, 0x41200073850],
    [0, 1, 2, 3, 2, 4, 5]⟩,
   ⟨8, 0o333411430141123310134443410434441340433114340331244330243443320, 0, 1, 4, 2,
    [0x131413285470, 0x141251032874, 0x151780345271, 0x160785340217, 0x170065032748,
    0x181350748132, 0x190220563817], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o334443430441143340131144410133141310243411320433413440443413340, 0, 1, 3, 3,
    [0x121401782604, 0x1a1780672315, 0x1b0668703215, 0x1c0272063851, 0x40400087462, 0x40200063851,
    0x1d0102634187], [0, 1, 2, 0, 3, 4, 5, 6, 3, 5]⟩]

/-- The networks of the lemmas of part 2433 are well formed and occur in no representation. -/
theorem dead2433 : ∀ p ∈ lemmas2433.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas297.map (fun l => (l.n, l.code)),
       lemmas1233.map (fun l => (l.n, l.code)),
       lemmas1245.map (fun l => (l.n, l.code)),
       lemmas1412.map (fun l => (l.n, l.code)),
       lemmas1576.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1897.map (fun l => (l.n, l.code)),
       lemmas1946.map (fun l => (l.n, l.code)),
       lemmas1958.map (fun l => (l.n, l.code)),
       lemmas1959.map (fun l => (l.n, l.code)),
       lemmas1963.map (fun l => (l.n, l.code)),
       lemmas1995.map (fun l => (l.n, l.code)),
       lemmas2070.map (fun l => (l.n, l.code)),
       lemmas2125.map (fun l => (l.n, l.code)),
       lemmas2193.map (fun l => (l.n, l.code)),
       lemmas2225.map (fun l => (l.n, l.code)),
       lemmas2229.map (fun l => (l.n, l.code)),
       lemmas2271.map (fun l => (l.n, l.code)),
       lemmas2282.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2310.map (fun l => (l.n, l.code)),
       lemmas2315.map (fun l => (l.n, l.code)),
       lemmas2316.map (fun l => (l.n, l.code)),
       lemmas2333.map (fun l => (l.n, l.code)),
       lemmas2366.map (fun l => (l.n, l.code)),
       lemmas2398.map (fun l => (l.n, l.code)),
       lemmas2425.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code))])
    (refs :=
      [(26, 5), (6, 21), (3, 25), (4, 8), (5, 5), (22, 23), (13, 26), (27, 11), (16, 15), (8, 23),
       (11, 14), (20, 31), (23, 10), (19, 0), (7, 30), (24, 30), (1, 21), (10, 24), (27, 13),
       (12, 31), (25, 24), (2, 11), (9, 20), (15, 10), (27, 9), (0, 18), (14, 17), (17, 19),
       (21, 7), (18, 13)])
    (imports :=
      [(8, 0o114214210431421140443234340232121420143143310244222420121313410),
       (8, 0o131414210421434340243321220122441410312143230424332140124242210),
       (8, 0o144231310342433430324114430231422220231344320311311330233141120),
       (8, 0o243134220221323420311313230414311140234331120324234330123134210),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o334314130141234310343444430413331440113123110344343130114433410),
       (8, 0o431443240312142330413431140143342110344413430343443430122334410),
       (8, 0o311443130143411110334441430413343340341444130333143430211431320),
       (8, 0o243213120414311440413333140334424130433133340443134340211343420),
       (8, 0o124334410333444230421144340143333210414341440314413130144434110),
       (8, 0o314443330433144140432334340121343310344412230133431410134334310),
       (8, 0o211434320134123110434321340433444340313314330414233140333243130),
       (8, 0o344413330313444430313444130223143120431143240333443330234411320),
       (6, 0o344130030344100430314004430130014110400314340),
       (8, 0o434141340312134330314444130134112110132414310331344330134412310),
       (8, 0o314343230431412140413324340431131140341443330413131440322211130),
       (8, 0o141234210434314440413321340443424140343333430414133440124243110),
       (8, 0o334144330414434340311414130133414110243441320134343410434143340),
       (7, 0o443334040134330410134203310144034310430334440104324310),
       (8, 0o442331240314334430134142110212334320143334110431312440324433330),
       (8, 0o334324130244213320443334440313334430114223110414133140413334140),
       (8, 0o312114230433432140343342330144313410343143430144334410122433410),
       (8, 0o212412320314443130434342140434344340324144330312434230133434110),
       (8, 0o131134410434312340334441330444314340131334410334144330142431310),
       (8, 0o341134330333244430411311340233413120214321320444433140334144430),
       (8, 0o341433130433424440131431310142343310134341410233242320114334310),
       (8, 0o433114440434433340411333340334414130231141320344334330143341410),
       (8, 0o433114440134133310444333340334414430243114320414334440143343110),
       (8, 0o443413340312414430333443130114442310434143140333144330134444310),
       (8, 0o333143430123444310144133210144413410344444430333414430144344310)])
    (CycleCode.dead_cons dead297 <|
      CycleCode.dead_cons dead1233 <|
      CycleCode.dead_cons dead1245 <|
      CycleCode.dead_cons dead1412 <|
      CycleCode.dead_cons dead1576 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1897 <|
      CycleCode.dead_cons dead1946 <|
      CycleCode.dead_cons dead1958 <|
      CycleCode.dead_cons dead1959 <|
      CycleCode.dead_cons dead1963 <|
      CycleCode.dead_cons dead1995 <|
      CycleCode.dead_cons dead2070 <|
      CycleCode.dead_cons dead2125 <|
      CycleCode.dead_cons dead2193 <|
      CycleCode.dead_cons dead2225 <|
      CycleCode.dead_cons dead2229 <|
      CycleCode.dead_cons dead2271 <|
      CycleCode.dead_cons dead2282 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2310 <|
      CycleCode.dead_cons dead2315 <|
      CycleCode.dead_cons dead2316 <|
      CycleCode.dead_cons dead2333 <|
      CycleCode.dead_cons dead2366 <|
      CycleCode.dead_cons dead2398 <|
      CycleCode.dead_cons dead2425 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
