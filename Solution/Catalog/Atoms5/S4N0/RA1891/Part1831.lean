/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part79
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part125
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part142
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part455
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part747
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part831
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1330
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1619
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1702
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1778
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1820
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1822
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1830
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1831
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1831. -/
def lemmas1831 : List CycleCode.ChunkLemma :=
  [⟨7, 0o434311040431340340113304310313031130240133120401433440, 0, 1, 4, 1, [0x00031624057,
    0x10501756243, 0x21041306527, 0x30415276034, 0x40773425106, 0x51226501743], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨8, 0o143341110331432430113433310414131140132443110321344330312312230, 0, 1, 4, 4,
    [0x60332658417, 0x70445386271, 0x81204235871, 0x91253426871, 0xa0442683571, 0xb0547825163,
    0xc1034157628, 0xd1783546217, 0xe0254326817, 0xf0554832671], [0, 1, 2, 3, 2, 4, 5, 6, 7, 8,
    9]⟩]

/-- The networks of the lemmas of part 1831 are well formed and occur in no representation. -/
theorem dead1831 : ∀ p ∈ lemmas1831.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas79.map (fun l => (l.n, l.code)),
       lemmas125.map (fun l => (l.n, l.code)),
       lemmas142.map (fun l => (l.n, l.code)),
       lemmas455.map (fun l => (l.n, l.code)),
       lemmas747.map (fun l => (l.n, l.code)),
       lemmas831.map (fun l => (l.n, l.code)),
       lemmas1330.map (fun l => (l.n, l.code)),
       lemmas1619.map (fun l => (l.n, l.code)),
       lemmas1702.map (fun l => (l.n, l.code)),
       lemmas1778.map (fun l => (l.n, l.code)),
       lemmas1820.map (fun l => (l.n, l.code)),
       lemmas1822.map (fun l => (l.n, l.code)),
       lemmas1830.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 26), (10, 1), (12, 0), (7, 15), (6, 20), (11, 2), (3, 4), (0, 10), (5, 8), (4, 2),
       (0, 12), (8, 18), (12, 1), (1, 0), (3, 5), (2, 29)])
    (imports :=
      [(8, 0o143133310123431410331443230141113310344341430443341440231414420),
       (8, 0o444143340131231410331444330414311340334421130133344310131434310),
       (8, 0o414431140131421110434444340133341310344344330111243410211434120),
       (8, 0o321141330114434210234311120343414330143444410331333430134143310),
       (8, 0o413114240133134110143333310124313410344113230414334440124334110),
       (8, 0o413241440311243130341343130334421430141421310431434440143441310),
       (8, 0o111443310431134140313311330114441110243413120433334440134143310),
       (8, 0o142313410133344410411332340113433110413131140433433140144343310),
       (8, 0o122431410131443210141342310134441410133341310331434330143443310),
       (8, 0o114413310311344130144434110313441430314134130133443110134344310),
       (8, 0o133413410411343340113133110434441140133133310443414340143343410),
       (8, 0o331143430144113310134441410334114330431414340333144330143411310),
       (8, 0o341411330314414430314431130344444130133144410331144330134343310),
       (8, 0o341133430131144410144331310413411440341314130433433440144341310),
       (8, 0o113314410413243140114333110443433140131124410434433340143341310),
       (8, 0o131334410241334320441341440113331410443331140134333410144433310)])
    (CycleCode.dead_cons dead79 <|
      CycleCode.dead_cons dead125 <|
      CycleCode.dead_cons dead142 <|
      CycleCode.dead_cons dead455 <|
      CycleCode.dead_cons dead747 <|
      CycleCode.dead_cons dead831 <|
      CycleCode.dead_cons dead1330 <|
      CycleCode.dead_cons dead1619 <|
      CycleCode.dead_cons dead1702 <|
      CycleCode.dead_cons dead1778 <|
      CycleCode.dead_cons dead1820 <|
      CycleCode.dead_cons dead1822 <|
      CycleCode.dead_cons dead1830 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
