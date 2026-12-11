/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part35
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part200
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part205
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part648
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1069
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1330
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1526
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1678
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1746
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1765
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1782
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1822
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1823
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1823. -/
def lemmas1823 : List CycleCode.ChunkLemma :=
  [⟨8, 0o114334410212343120342214130413332440143332110344423430143133410, 0, 1, 2, 4,
    [0x00785724016, 0x10224576813, 0x21204167825, 0x30787264531], [0, 1, 2, 3]⟩,
   ⟨8, 0o111344310341313130314111430313431130344434130144113410333144430, 0, 1, 2, 1,
    [0x40147502683, 0x50350618342, 0x60785136042, 0x71040725368, 0x80153426780, 0x91608735124,
    0xa0510856342, 0xb1103476582, 0xc1608156342, 0xd0165203784, 0xe0263247850, 0xf1163274580,
    0x100638061542, 0x111307248536], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13]⟩]

/-- The networks of the lemmas of part 1823 are well formed and occur in no representation. -/
theorem dead1823 : ∀ p ∈ lemmas1823.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas35.map (fun l => (l.n, l.code)),
       lemmas200.map (fun l => (l.n, l.code)),
       lemmas205.map (fun l => (l.n, l.code)),
       lemmas229.map (fun l => (l.n, l.code)),
       lemmas648.map (fun l => (l.n, l.code)),
       lemmas1069.map (fun l => (l.n, l.code)),
       lemmas1330.map (fun l => (l.n, l.code)),
       lemmas1458.map (fun l => (l.n, l.code)),
       lemmas1526.map (fun l => (l.n, l.code)),
       lemmas1678.map (fun l => (l.n, l.code)),
       lemmas1746.map (fun l => (l.n, l.code)),
       lemmas1765.map (fun l => (l.n, l.code)),
       lemmas1782.map (fun l => (l.n, l.code)),
       lemmas1822.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 22), (2, 1), (13, 0), (0, 10), (11, 9), (6, 6), (9, 19), (10, 26), (3, 5), (4, 20),
       (7, 4), (1, 10), (8, 13), (6, 9), (5, 13), (3, 6), (9, 20), (13, 1)])
    (imports :=
      [(8, 0o411324240123122110344411230143333410331214430134243310422131340),
       (8, 0o123343110341134230122243410114331210342412130413324440414432140),
       (8, 0o414323140413414140333424130144233310141243410323144430214221220),
       (8, 0o143122410314134430312133130122414110343212230422312440444343240),
       (8, 0o134141310134123310143214310432414440323413330211222220133143110),
       (8, 0o131213410332444330131431310143122310112141410333443130144312310),
       (8, 0o411321240113134110413311140143333110343213430441333440124133410),
       (8, 0o311443230431342140314111330344241130142434410113414410222122120),
       (8, 0o134312110331314330141244310342431430123131410232122220214443320),
       (8, 0o243143320113123410413313140134413110134413310143234310133144410),
       (8, 0o311143130213444120431421140313413330143441110333443430114243310),
       (8, 0o334412330441124340134114410112341310424114140232212220234134320),
       (8, 0o241433320124212410113411210414344140134323110443144340132134410),
       (8, 0o333113430411143340434213140432411340323114330213422220143143110),
       (8, 0o134123310333214330142444310123413410113222210223143120134443210),
       (8, 0o141342410444123440313231430112434110423413140212222220243343120),
       (8, 0o141413310231214420331441330134341310131121310343144330134431410),
       (8, 0o433213440314141330133443110144324310234113420143444310141434410)])
    (CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead200 <|
      CycleCode.dead_cons dead205 <|
      CycleCode.dead_cons dead229 <|
      CycleCode.dead_cons dead648 <|
      CycleCode.dead_cons dead1069 <|
      CycleCode.dead_cons dead1330 <|
      CycleCode.dead_cons dead1458 <|
      CycleCode.dead_cons dead1526 <|
      CycleCode.dead_cons dead1678 <|
      CycleCode.dead_cons dead1746 <|
      CycleCode.dead_cons dead1765 <|
      CycleCode.dead_cons dead1782 <|
      CycleCode.dead_cons dead1822 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
