/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part16
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part17

/-!
# The refutation of $1803_{3013}$, part 18
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 18. -/
def lemmas18 : List CycleCode.ChunkLemma :=
  [⟨6, 0o434110040114400310144004110420014440100144210, 0, 1, 4, 3, [0o00002534106,
    0o11200543601, 0o20103250461, 0o30000542316], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 18 are well formed and occur in no representation. -/
theorem dead18 : ∀ p ∈ lemmas18.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 3), (1, 0), (0, 30), (3, 3)])
    (imports :=
      [(7, 0o411421040341120130144101410441041440130214410401211340),
       (6, 0o422110040114400210144002110420014440100144210),
       (7, 0o134114010421140340144104210441011440140114410304411430),
       (7, 0o142414010443130440114302410144043110430114440304334330)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
