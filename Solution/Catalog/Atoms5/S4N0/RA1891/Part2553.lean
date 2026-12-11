/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1743
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1982
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1991
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2063
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2266
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2324
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2331
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2343
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2358
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2457
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2501
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2506
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2538
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2552
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2553
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2553. -/
def lemmas2553 : List CycleCode.ChunkLemma :=
  [⟨8, 0o131443410322441330333411230244342320141443410333444430141131310, 0, 1, 4, 4,
    [0x01000047128, 0x01000174028, 0x10781320574, 0x20100003187, 0x30781234705, 0x41074516208,
    0x51147016285, 0x61247321850, 0x70415280374, 0x80430185274, 0x91070241358, 0xa1638214705,
    0xb1402583147, 0xc0001374528, 0xd0121304785, 0xe0134721085, 0xf1132047185, 0x101412380547,
    0x111202741853, 0x120343528710, 0x130475280341, 0x141023715048, 0x150110473285], [0, 0, 0, 0,
    1, 1, 1, 1, 1, 1, 2, 3, 2, 3, 2, 4, 3, 4, 3, 4, 5, 6, 7, 7, 8, 9, 8, 10, 11, 10, 12, 13, 5, 6,
    14, 14, 15, 3, 15, 16, 3, 16, 17, 17, 17, 18, 19, 18, 19, 18, 20, 20, 21, 21, 21, 22, 3, 22,
    3, 22]⟩]

/-- The networks of the lemmas of part 2553 are well formed and occur in no representation. -/
theorem dead2553 : ∀ p ∈ lemmas2553.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1414.map (fun l => (l.n, l.code)),
       lemmas1743.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1963.map (fun l => (l.n, l.code)),
       lemmas1982.map (fun l => (l.n, l.code)),
       lemmas1991.map (fun l => (l.n, l.code)),
       lemmas2063.map (fun l => (l.n, l.code)),
       lemmas2266.map (fun l => (l.n, l.code)),
       lemmas2324.map (fun l => (l.n, l.code)),
       lemmas2331.map (fun l => (l.n, l.code)),
       lemmas2343.map (fun l => (l.n, l.code)),
       lemmas2358.map (fun l => (l.n, l.code)),
       lemmas2379.map (fun l => (l.n, l.code)),
       lemmas2457.map (fun l => (l.n, l.code)),
       lemmas2501.map (fun l => (l.n, l.code)),
       lemmas2506.map (fun l => (l.n, l.code)),
       lemmas2538.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2552.map (fun l => (l.n, l.code))])
    (refs :=
      [(17, 0), (1, 16), (2, 5), (4, 6), (18, 0), (12, 19), (14, 28), (5, 3), (6, 22), (13, 1),
       (11, 29), (6, 23), (8, 28), (10, 26), (16, 3), (13, 2), (8, 29), (9, 29), (15, 5), (7, 6),
       (0, 8), (3, 22)])
    (imports :=
      [(6, 0o431430040133400310431001340430043340100341310),
       (8, 0o431413340431434340113421310334441130143143310333344430134243310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o413334240344314130144333410241334420133334410434131340124333310),
       (8, 0o144133410432341440344114330341312430311334430443411140341131430),
       (8, 0o143231410341344430114313410343321130344334430441433440144134410),
       (8, 0o123314410334443230131413310444434340331141430234444320143141310),
       (8, 0o434143440311333330331444130413311340143431110423343440143433210),
       (8, 0o141314210141343410443341440131331410333133330444431340123433410),
       (8, 0o331434430441113340341441430324441430333311230414144340243443120),
       (8, 0o113231410434132140433443340341324330144313410341341430142434410),
       (8, 0o413114340441433140143443410234111420323143330344344230133413410),
       (8, 0o114313410434434140423124340134134210343143330323314430344213230),
       (8, 0o313443330414344140124333110344144230113434410333434130234313320),
       (8, 0o241413320144333410434331440333344330144134310413333440133334110),
       (8, 0o112334410433444140431312340134433310444341340334434430244144320),
       (8, 0o433133440134433310114233310311414130143344110443321440143343410),
       (8, 0o434131140334341330144434310344214430333334430111444310411323140),
       (8, 0o234314320311441330313414130443331140144143410344443430131134410),
       (8, 0o341441330311334430431431140423441340131431210241343320434341440),
       (8, 0o134443310334124330443144340313344430141413110433213440134431310),
       (8, 0o143434410341341430124333410443341240133334410434433340141333310)])
    (CycleCode.dead_cons dead1414 <|
      CycleCode.dead_cons dead1743 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1963 <|
      CycleCode.dead_cons dead1982 <|
      CycleCode.dead_cons dead1991 <|
      CycleCode.dead_cons dead2063 <|
      CycleCode.dead_cons dead2266 <|
      CycleCode.dead_cons dead2324 <|
      CycleCode.dead_cons dead2331 <|
      CycleCode.dead_cons dead2343 <|
      CycleCode.dead_cons dead2358 <|
      CycleCode.dead_cons dead2379 <|
      CycleCode.dead_cons dead2457 <|
      CycleCode.dead_cons dead2501 <|
      CycleCode.dead_cons dead2506 <|
      CycleCode.dead_cons dead2538 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2552 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
