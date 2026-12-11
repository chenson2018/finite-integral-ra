/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1087
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1263
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1282
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1859
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1865
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1873
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1873. -/
def lemmas1873 : List CycleCode.ChunkLemma :=
  [⟨8, 0o143424310134334410411343340124144110413231240214334120134413110, 0, 1, 3, 3,
    [0x01143610587, 0x11117023486, 0x20063405178], [0, 1, 2, 0]⟩,
   ⟨8, 0o134343310433433340413144340134133110444443340333314430233414320, 0, 1, 2, 3,
    [0x31305438267, 0x41223576804], [0, 1]⟩]

/-- The networks of the lemmas of part 1873 are well formed and occur in no representation. -/
theorem dead1873 : ∀ p ∈ lemmas1873.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1087.map (fun l => (l.n, l.code)),
       lemmas1263.map (fun l => (l.n, l.code)),
       lemmas1282.map (fun l => (l.n, l.code)),
       lemmas1859.map (fun l => (l.n, l.code)),
       lemmas1865.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 21), (3, 2), (1, 30), (4, 6), (0, 3)])
    (imports :=
      [(8, 0o143134410314113430431313140144314310344311430334134430143134310),
       (8, 0o312134430423411140141432210321413430123341210144141210341343430),
       (8, 0o434131440131142310144334310413311440344314130431433440142334310),
       (8, 0o313244430313434130144433110134423410121444310334344230144341310),
       (8, 0o343314430144131410432333440124334310144112210234334420141334310)])
    (CycleCode.dead_cons dead1087 <|
      CycleCode.dead_cons dead1263 <|
      CycleCode.dead_cons dead1282 <|
      CycleCode.dead_cons dead1859 <|
      CycleCode.dead_cons dead1865 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
