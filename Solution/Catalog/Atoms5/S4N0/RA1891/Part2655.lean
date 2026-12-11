/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1004
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2654
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2655
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2655. -/
def lemmas2655 : List CycleCode.ChunkLemma :=
  [⟨8, 0o343431430443111440334113430412443340443314140331112430441143340, 0, 1, 3, 1,
    [0x00300068734, 0x10400084250, 0x00400385704, 0x10200034850, 0x20100006784, 0x10400082405,
    0x30100024683, 0x40101654283, 0x50116240583], [0, 1, 2, 1, 3, 2, 4, 5, 5, 5, 6, 7, 5, 8]⟩,
   ⟨5, 0o343300030144000410340003430100034410, 0, 1, 3, 4, [0x11300035210, 0x60200032510,
    0x21400054210, 0x01200012534, 0x30200032510, 0x20200023510], [0, 0, 1, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 2655 are well formed and occur in no representation. -/
theorem dead2655 : ∀ p ∈ lemmas2655.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1004.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2654.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (3, 6), (4, 4), (1, 5), (0, 8), (0, 9), (2, 0)])
    (imports :=
      [(6, 0o134340010433400340413004340430033140400443340),
       (5, 0o413300040134000110430003340100034310), (5, 0o143400010344000430430003440100044310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o411433340112314110441331140343342430144331410443133440134334410),
       (8, 0o132411410141433310134442410434441340133144310331344330243443320),
       (5, 0o114400010334000130430004340100044310)])
    (CycleCode.dead_cons dead1004 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2654 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
