/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part389
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part547
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part555
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part582
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part601
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part602
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1292
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1374
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1454
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1627
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1773
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1820
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1827
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1828
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1828. -/
def lemmas1828 : List CycleCode.ChunkLemma :=
  [⟨8, 0o422411340113414210214422120144343110343144430311144430434233140, 0, 1, 3, 3,
    [0x01628034561, 0x11786017253, 0x20223504861, 0x31507832461], [0, 1, 2, 3, 3]⟩,
   ⟨8, 0o113434410443143140131243410341343330431311440134421310143431310, 0, 1, 2, 3,
    [0x41120615783, 0x50165427380, 0x61536875214], [0, 1, 2, 0]⟩,
   ⟨8, 0o424133440414331240113324110311314130434333140413331340141234110, 0, 1, 4, 4,
    [0x71406283417, 0x50784126357, 0x81046123078, 0x90787254361, 0xa1036102478, 0xb1016023478,
    0xc0043162078, 0xd0064312078], [0, 1, 2, 3, 4, 5, 0, 2, 6, 7, 6]⟩,
   ⟨8, 0o133413410141323310443143440344141430133133410343214330143413410, 0, 1, 2, 4,
    [0xe1037614028, 0x51126573480, 0xf1000271548], [0, 1, 0, 2]⟩]

/-- The networks of the lemmas of part 1828 are well formed and occur in no representation. -/
theorem dead1828 : ∀ p ∈ lemmas1828.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas389.map (fun l => (l.n, l.code)),
       lemmas547.map (fun l => (l.n, l.code)),
       lemmas555.map (fun l => (l.n, l.code)),
       lemmas582.map (fun l => (l.n, l.code)),
       lemmas601.map (fun l => (l.n, l.code)),
       lemmas602.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1292.map (fun l => (l.n, l.code)),
       lemmas1374.map (fun l => (l.n, l.code)),
       lemmas1454.map (fun l => (l.n, l.code)),
       lemmas1627.map (fun l => (l.n, l.code)),
       lemmas1773.map (fun l => (l.n, l.code)),
       lemmas1820.map (fun l => (l.n, l.code)),
       lemmas1827.map (fun l => (l.n, l.code))])
    (refs :=
      [(13, 0), (11, 6), (9, 29), (12, 1), (0, 1), (13, 1), (1, 27), (10, 23), (7, 22), (2, 11),
       (3, 9), (4, 0), (2, 6), (5, 11), (8, 17), (6, 16)])
    (imports :=
      [(8, 0o114333410431134140442334340114331410213312120133334110144333310),
       (8, 0o344214330313314430341244130143323410123131410344123230134433410),
       (8, 0o341414330131434410221141320334441230414141340434314140134444310),
       (8, 0o444143340131231410331444330414311340334421130133344310131434310),
       (8, 0o411144340413321140331141130234413320124431310334214230131444310),
       (8, 0o441131340111314410433331140343311330444333440111133410234334120),
       (8, 0o413434440413133140314443130143443110121314410134343210143441310),
       (8, 0o113341310413143140131343110433133340441411340131433410433411340),
       (8, 0o111443310443134140341431430314143430314411130333344130134314310),
       (8, 0o311433430324143130314341230114344110311314130433434140343431330),
       (8, 0o343341430414133440131433110143334310141411410331343430143331310),
       (8, 0o413414340143133110134333410314143330414114140334334130433314340),
       (8, 0o311134430344413130341341430314114430133341110444134340143413410),
       (8, 0o143314410311344430344133130413431440133134110444413340144343410),
       (8, 0o314441430144313110234424420314344330131434110321144330143231210),
       (6, 0o144330010444300440133004410330034330100333310)])
    (CycleCode.dead_cons dead389 <|
      CycleCode.dead_cons dead547 <|
      CycleCode.dead_cons dead555 <|
      CycleCode.dead_cons dead582 <|
      CycleCode.dead_cons dead601 <|
      CycleCode.dead_cons dead602 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1292 <|
      CycleCode.dead_cons dead1374 <|
      CycleCode.dead_cons dead1454 <|
      CycleCode.dead_cons dead1627 <|
      CycleCode.dead_cons dead1773 <|
      CycleCode.dead_cons dead1820 <|
      CycleCode.dead_cons dead1827 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
