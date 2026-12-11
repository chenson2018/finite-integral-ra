/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2453
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2464
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2493
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2495

/-!
# The refutation of $1891_{3013}$, part 2496
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2496. -/
def lemmas2496 : List CycleCode.ChunkLemma :=
  [⟨7, 0o144343010134430410332104330431034340310442330303311130, 0, 1, 1, 4, [0o00150241376,
    0o11360327145, 0o21134012576, 0o31512746503, 0o41360217345, 0o51265412730], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 2496 are well formed and occur in no representation. -/
theorem dead2496 : ∀ p ∈ lemmas2496.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2453.map (fun l => (l.n, l.code)),
       lemmas2464.map (fun l => (l.n, l.code)),
       lemmas2493.map (fun l => (l.n, l.code)),
       lemmas2495.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 14), (2, 1), (3, 0), (1, 25), (3, 1)])
    (imports :=
      [(8, 0o341431130113113410334331130234443320344314330441134440213344420),
       (8, 0o434133140111414310334444130444311340334344430233144320114434310),
       (8, 0o414343340124133110414144240433334140344414330413313440233434120),
       (8, 0o432334440344313330341142430311434430143331110444111440143443410),
       (8, 0o443133140141114410433433440342311330432313440443142340114332410),
       (8, 0o133443410133244310243413320434443440331423330413444340144141110)])
    (CycleCode.dead_cons dead2453 <|
      CycleCode.dead_cons dead2464 <|
      CycleCode.dead_cons dead2493 <|
      CycleCode.dead_cons dead2495 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
