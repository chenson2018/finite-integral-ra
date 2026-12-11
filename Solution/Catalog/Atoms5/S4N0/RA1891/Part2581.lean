/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part45
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part539
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part993
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2176
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2180
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2194
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2200
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2397
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2504
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2518
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2581
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2581. -/
def lemmas2581 : List CycleCode.ChunkLemma :=
  [⟨8, 0o124112310134444210441334340314314430331141130122434310134331210, 0, 1, 4, 3,
    [0x00200054801, 0x11317358046, 0x20103461785, 0x31006241358], [0, 1, 0, 0, 2, 3]⟩,
   ⟨8, 0o212413220424313140434132240413344340334134130443113340123334410, 0, 1, 3, 4,
    [0x00200043810, 0x11307548132, 0x20115320784, 0x40135062184, 0x50030625148], [0, 0, 0, 0, 0,
    0, 1, 1, 2, 3, 2, 4]⟩,
   ⟨8, 0o214213220442133140344134430433422440333114330443313340123343410, 0, 1, 3, 4,
    [0x00200034810, 0x61272341805, 0x71124701583, 0x80020457138], [0, 0, 0, 1, 2, 3]⟩,
   ⟨8, 0o344443330431344440133334310314341330141433110443434440134331410, 0, 1, 4, 3,
    [0x90300028410, 0x91200054810, 0xa0300028410, 0x01300028401, 0xa1200054810, 0x00100013087,
    0x90100032087], [0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 3, 4, 5, 6, 1, 6, 6, 6]⟩,
   ⟨8, 0o344131430331444430124334310144111210432344440311434330144312110, 0, 1, 3, 4,
    [0xb0057461028, 0xc0272106854, 0x90100010786, 0xd0317068245, 0xe1783526410, 0x91100071382,
    0x91100001285, 0xf0072103658, 0x01200067802, 0x100658461720, 0x110106317285, 0x00100007185],
    [0, 1, 2, 3, 0, 4, 5, 2, 6, 6, 7, 8, 2, 9, 10, 8, 11, 2]⟩]

/-- The networks of the lemmas of part 2581 are well formed and occur in no representation. -/
theorem dead2581 : ∀ p ∈ lemmas2581.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas45.map (fun l => (l.n, l.code)),
       lemmas539.map (fun l => (l.n, l.code)),
       lemmas993.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2176.map (fun l => (l.n, l.code)),
       lemmas2180.map (fun l => (l.n, l.code)),
       lemmas2193.map (fun l => (l.n, l.code)),
       lemmas2194.map (fun l => (l.n, l.code)),
       lemmas2200.map (fun l => (l.n, l.code)),
       lemmas2397.map (fun l => (l.n, l.code)),
       lemmas2437.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2504.map (fun l => (l.n, l.code)),
       lemmas2518.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code))])
    (refs :=
      [(14, 6), (9, 10), (6, 28), (6, 2), (4, 20), (5, 29), (10, 13), (7, 14), (6, 19), (3, 5),
       (11, 0), (8, 12), (13, 3), (13, 4), (0, 22), (2, 31), (12, 20), (1, 20)])
    (imports :=
      [(5, 0o413300040134000110430003340100034310),
       (8, 0o244413320124431410311434230143144110334141430433343340431314340),
       (8, 0o134134310343144330344444430413113440233314120124443310134413210),
       (8, 0o324114330343314230114134410343313130444134440334113430134334310),
       (8, 0o344334430344144430341334430311234430431311140434431340144321310),
       (8, 0o443334440343133430341223430441333440144311410344321430143234410),
       (8, 0o123442110443433240341433430433443440311441330412343140413341140),
       (8, 0o413334440334433130241123320144434410134341410334314330143244310),
       (8, 0o434143340432133340343444330114412410323413130343344230133443410),
       (5, 0o114400010434000140430004340100044310), (5, 0o114400010334000130430004340100044310),
       (8, 0o413334140431434140341423330444331440134341410134344310114234310),
       (8, 0o314314430314144130144344110433134440133114310124433310144413210),
       (8, 0o114434310431344140431134340343341330121331410444413240134331410),
       (8, 0o411143440231142120341441330334111430433411340313444330142413110),
       (8, 0o314134430314444130134344110243314320121344410334433230144431310),
       (8, 0o113344310234143120344413330434434440131414310344444330133141410),
       (8, 0o421413340143433210314321430134343110344144330443334440133234410)])
    (CycleCode.dead_cons dead45 <|
      CycleCode.dead_cons dead539 <|
      CycleCode.dead_cons dead993 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2176 <|
      CycleCode.dead_cons dead2180 <|
      CycleCode.dead_cons dead2193 <|
      CycleCode.dead_cons dead2194 <|
      CycleCode.dead_cons dead2200 <|
      CycleCode.dead_cons dead2397 <|
      CycleCode.dead_cons dead2437 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2504 <|
      CycleCode.dead_cons dead2518 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
