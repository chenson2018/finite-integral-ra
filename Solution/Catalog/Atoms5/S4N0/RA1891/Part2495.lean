/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part480
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part666
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part671
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part874
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part937
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part938
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1319
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2260
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2292
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2333
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2362
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2421
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2490
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2494
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2495
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2495. -/
def lemmas2495 : List CycleCode.ChunkLemma :=
  [⟨8, 0o432334440344313330341142430311434430143331110444111440143443410, 0, 1, 4, 2,
    [0x01142073186, 0x11046210378, 0x21227043861, 0x30067214308, 0x40236217804, 0x51520837461,
    0x60073624108, 0x71140321687, 0x80023064178, 0x91032016478, 0xa1402783416, 0xb0116240387,
    0xc1032164078, 0xd1012046378], [0, 1, 2, 3, 4, 2, 3, 4, 2, 3, 5, 6, 5, 6, 5, 6, 7, 8, 9, 7, 8,
    9, 10, 11, 10, 11, 10, 12, 13, 12, 13]⟩,
   ⟨8, 0o133443410133244310243413320434443440331423330413444340144141110, 0, 1, 2, 4,
    [0x21264157830, 0xa1416487503, 0x51561874530, 0x01156147083, 0x71151760384, 0xc1076035148,
    0x30034605718, 0x60047365018, 0x80067135048, 0x40273604815, 0xb0103651784, 0x11053601748,
    0x91076103548, 0xd1006153748], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 6, 7]⟩,
   ⟨8, 0o444431340311443430133344110332341330421343340141432210133431410, 0, 1, 4, 4,
    [0xe0782376054, 0xf1628603754, 0x100400085730, 0x111365248037, 0x121784257603, 0x130785427630,
    0x140300708651, 0x150257012846, 0x100100012086], [0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 2]⟩]

/-- The networks of the lemmas of part 2495 are well formed and occur in no representation. -/
theorem dead2495 : ∀ p ∈ lemmas2495.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas480.map (fun l => (l.n, l.code)),
       lemmas666.map (fun l => (l.n, l.code)),
       lemmas671.map (fun l => (l.n, l.code)),
       lemmas874.map (fun l => (l.n, l.code)),
       lemmas937.map (fun l => (l.n, l.code)),
       lemmas938.map (fun l => (l.n, l.code)),
       lemmas1319.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1963.map (fun l => (l.n, l.code)),
       lemmas2260.map (fun l => (l.n, l.code)),
       lemmas2292.map (fun l => (l.n, l.code)),
       lemmas2333.map (fun l => (l.n, l.code)),
       lemmas2362.map (fun l => (l.n, l.code)),
       lemmas2421.map (fun l => (l.n, l.code)),
       lemmas2490.map (fun l => (l.n, l.code)),
       lemmas2494.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 20), (8, 13), (15, 0), (15, 4), (15, 3), (15, 1), (15, 5), (1, 14), (5, 28), (4, 23),
       (15, 2), (9, 28), (2, 21), (3, 13), (15, 6), (11, 26), (7, 5), (13, 19), (6, 17), (0, 22),
       (14, 0), (10, 3)])
    (imports :=
      [(8, 0o132414310341314330341342430431341440333131330214131320134433110),
       (8, 0o311342430414334140331411130133234310433431340432343340144123310),
       (8, 0o431124340324133330343411230413114440133213110124343310133113210),
       (8, 0o431443140342342330411421440141242110341431430313441430412221140),
       (8, 0o414313340314334130432414140421134340142132210413341440434112140),
       (8, 0o321414330343341230112121410443343140233132420314413330131233110),
       (8, 0o343244230413431440341313130144223410142441410124334410421122240),
       (8, 0o341134230431433440133141310342411330123343410134312210123443310),
       (8, 0o143143210343431430341443430414113440123441110423344240221413220),
       (8, 0o143344110334142430143333310113234410334413130244433320112324410),
       (8, 0o333431430421134340142333210312141430433312140131332310144313310),
       (8, 0o141142410343434430141231410431213440344441330432321440144324310),
       (8, 0o133444310341342330111323410343141130324431430334433230132214310),
       (8, 0o311133230314142130344331130342414430334314430433432340122344310),
       (8, 0o111341410434433140411331340434434140331441330431334340143341310),
       (8, 0o133344410431413340413413340143431110344443430334143430143144310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o431141340411343340413341140344311130334433430141434310333434430),
       (8, 0o311443330413144140443331140343443430343413430413433440134343110),
       (8, 0o341114430134334410341331330344414430443131440134334410144343310),
       (6, 0o334410030434100340134004310340044330300114430),
       (8, 0o443311340313144430144333110142433410334114430431432340134344310)])
    (CycleCode.dead_cons dead480 <|
      CycleCode.dead_cons dead666 <|
      CycleCode.dead_cons dead671 <|
      CycleCode.dead_cons dead874 <|
      CycleCode.dead_cons dead937 <|
      CycleCode.dead_cons dead938 <|
      CycleCode.dead_cons dead1319 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1963 <|
      CycleCode.dead_cons dead2260 <|
      CycleCode.dead_cons dead2292 <|
      CycleCode.dead_cons dead2333 <|
      CycleCode.dead_cons dead2362 <|
      CycleCode.dead_cons dead2421 <|
      CycleCode.dead_cons dead2490 <|
      CycleCode.dead_cons dead2494 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
