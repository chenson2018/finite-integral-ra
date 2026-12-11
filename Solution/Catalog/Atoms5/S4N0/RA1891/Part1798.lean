/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1555
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1639
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1711
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1746
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1779
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1783
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1786
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1794
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1797
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1798
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1798. -/
def lemmas1798 : List CycleCode.ChunkLemma :=
  [⟨8, 0o114234110213132120131344110431423340341311330134331410312441330, 0, 1, 4, 4,
    [0x00041025738, 0x11051204638, 0x21526815403, 0x30648503612, 0x41504823751, 0x50401485237,
    0x60124031685, 0x71003461258], [0, 0, 1, 2, 3, 4, 4, 5, 6, 7]⟩,
   ⟨7, 0o143143010413140440332103130134013310230412320303414330, 0, 1, 4, 4, [0x80776532140,
    0x90563702451, 0xa1400276340, 0xb0551743206, 0xc0607621453, 0xd0772635104], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 1798 are well formed and occur in no representation. -/
theorem dead1798 : ∀ p ∈ lemmas1798.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1555.map (fun l => (l.n, l.code)),
       lemmas1639.map (fun l => (l.n, l.code)),
       lemmas1711.map (fun l => (l.n, l.code)),
       lemmas1746.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1779.map (fun l => (l.n, l.code)),
       lemmas1783.map (fun l => (l.n, l.code)),
       lemmas1786.map (fun l => (l.n, l.code)),
       lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1794.map (fun l => (l.n, l.code)),
       lemmas1797.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 16), (1, 2), (9, 0), (10, 0), (3, 13), (8, 21), (6, 2), (6, 1), (2, 31), (0, 3),
       (4, 3), (7, 18), (10, 2), (7, 19)])
    (imports :=
      [(8, 0o143144210313444430341143130133313410131441310224413320124431210),
       (8, 0o413124440141433110441443440321311430132241210414341340143432110),
       (8, 0o141144410142124410312321430414312140134412110334234330144234310),
       (8, 0o214411320342143130432314440123342310343112230311433430133133110),
       (8, 0o334113430443311340314134430441113140243134420133111410441313340),
       (7, 0o143144010313440430341303130131013410330441330204431320),
       (8, 0o333114130441131340132443410433311340343112330124343410111433210),
       (8, 0o132443310343444330114142410412343140143444110133412410134433310),
       (8, 0o131441410131443310131441310133441310233441320231443320143443310),
       (8, 0o333141430141313310441343440314311430332431130421134340143432210),
       (6, 0o311440030113300110434001140430043340100434310),
       (8, 0o134134110423234340414434240331413130143324310314341430314343130),
       (8, 0o433314440144133310144133410233134420213114320434313140143313310),
       (8, 0o413344440113233110314343130134333110144424310324334430143434210)])
    (CycleCode.dead_cons dead1555 <|
      CycleCode.dead_cons dead1639 <|
      CycleCode.dead_cons dead1711 <|
      CycleCode.dead_cons dead1746 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1779 <|
      CycleCode.dead_cons dead1783 <|
      CycleCode.dead_cons dead1786 <|
      CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1794 <|
      CycleCode.dead_cons dead1797 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
