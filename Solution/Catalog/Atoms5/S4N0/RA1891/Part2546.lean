/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part953
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1743
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1789
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1969
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1991
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2245
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2263
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2266
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2279
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2283
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2358
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2362
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2397
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2421
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2456
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2499
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2545
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2546
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2546. -/
def lemmas2546 : List CycleCode.ChunkLemma :=
  [⟨8, 0o341244330432314440121131310143422210112431410334113130134342310, 0, 1, 4, 4,
    [0x01000074128, 0x10100015087, 0x21786251347, 0x01000147028, 0x30506812547, 0x40574825061,
    0x51320458761, 0x61240712856, 0x71525840716, 0x80787102463, 0x90150741682, 0xa1101427586,
    0xb0040725168, 0xc1782540716, 0xd0042716508, 0xe1017045268, 0xf0420587461, 0x101201274865,
    0x110075240168, 0x120504872156, 0x130210742865, 0x140658014762, 0x150474186052,
    0x161005127468, 0x170264752801, 0x181174521086], [0, 0, 0, 1, 2, 3, 4, 3, 5, 3, 3, 6, 7, 8, 9,
    1, 10, 11, 12, 13, 9, 14, 15, 16, 6, 7, 8, 17, 1, 10, 11, 12, 13, 18, 6, 8, 11, 13, 19, 20, 1,
    21, 22, 23, 24, 25, 19, 20, 1, 21, 22, 23, 19, 22]⟩]

/-- The networks of the lemmas of part 2546 are well formed and occur in no representation. -/
theorem dead2546 : ∀ p ∈ lemmas2546.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas953.map (fun l => (l.n, l.code)),
       lemmas1414.map (fun l => (l.n, l.code)),
       lemmas1743.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1789.map (fun l => (l.n, l.code)),
       lemmas1969.map (fun l => (l.n, l.code)),
       lemmas1991.map (fun l => (l.n, l.code)),
       lemmas2245.map (fun l => (l.n, l.code)),
       lemmas2263.map (fun l => (l.n, l.code)),
       lemmas2266.map (fun l => (l.n, l.code)),
       lemmas2279.map (fun l => (l.n, l.code)),
       lemmas2283.map (fun l => (l.n, l.code)),
       lemmas2358.map (fun l => (l.n, l.code)),
       lemmas2362.map (fun l => (l.n, l.code)),
       lemmas2379.map (fun l => (l.n, l.code)),
       lemmas2397.map (fun l => (l.n, l.code)),
       lemmas2421.map (fun l => (l.n, l.code)),
       lemmas2424.map (fun l => (l.n, l.code)),
       lemmas2456.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2499.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2545.map (fun l => (l.n, l.code))])
    (refs :=
      [(21, 0), (19, 0), (0, 3), (2, 14), (6, 2), (17, 27), (15, 14), (12, 27), (11, 14), (5, 28),
       (3, 25), (1, 4), (13, 8), (20, 3), (22, 0), (14, 27), (11, 15), (18, 31), (9, 3), (4, 25),
       (16, 8), (9, 4), (7, 29), (8, 3), (10, 2)])
    (imports :=
      [(6, 0o431430040133400310431001340430043340100341310),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o114324410431244140141334310121331410143221210124431410144333210),
       (8, 0o441334340113433410414331140313433130144344110144333410133344410),
       (8, 0o134433410341433330144244410133341410341344330413323440143431110),
       (8, 0o431434440343431330141441410133143410113341310434343140141413310),
       (8, 0o314341430414343140334344130431134340414434340111431110343414130),
       (8, 0o143434410114313410431323140314444330413331140344134130143243410),
       (8, 0o344332130434132440133114310344234330431313440312314330212121120),
       (8, 0o341143130341443430143341410333411430143443310133433410313443330),
       (8, 0o134443310443131340311444430314443130314411130333344130131444310),
       (8, 0o414133340333144130444334340133313410144314310143433410134334410),
       (8, 0o434313240134344310143134310314434430413133140343414130124343410),
       (8, 0o413314140433133140434333340111433310441114140334331430413341340),
       (8, 0o314141330413344140344334130134113410133434310441434340134313410),
       (8, 0o313443330343441130441413440312443430134441110333442330131144310),
       (8, 0o144333410434311440334414330144334310441334440213144420341131130),
       (8, 0o441343340113144410433331140433333340144413310143433410234334420),
       (8, 0o443313440314313430144113110444334440313134430113114110443133140),
       (8, 0o143341110343443430143343410433133440431443340111433310413411140),
       (8, 0o331144130443314340143431410341313430134433410344141330314334430),
       (8, 0o141334410333414430411131340144433110443341440334114430144343310),
       (8, 0o414433340113133110434134140334343330144314310443314440133334410),
       (8, 0o334314130114143310443344140133134410433113340444433340113413410),
       (8, 0o133344410134314310114333310443434140131434410334133330144341310)])
    (CycleCode.dead_cons dead953 <|
      CycleCode.dead_cons dead1414 <|
      CycleCode.dead_cons dead1743 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1789 <|
      CycleCode.dead_cons dead1969 <|
      CycleCode.dead_cons dead1991 <|
      CycleCode.dead_cons dead2245 <|
      CycleCode.dead_cons dead2263 <|
      CycleCode.dead_cons dead2266 <|
      CycleCode.dead_cons dead2279 <|
      CycleCode.dead_cons dead2283 <|
      CycleCode.dead_cons dead2358 <|
      CycleCode.dead_cons dead2362 <|
      CycleCode.dead_cons dead2379 <|
      CycleCode.dead_cons dead2397 <|
      CycleCode.dead_cons dead2421 <|
      CycleCode.dead_cons dead2424 <|
      CycleCode.dead_cons dead2456 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2499 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2545 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
