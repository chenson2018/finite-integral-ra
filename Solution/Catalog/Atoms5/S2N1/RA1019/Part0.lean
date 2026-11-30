/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base

/-!
# The refutation of $1019_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o441340030413400330432001130210044420100332110, 0, 1, 3, 1, [], []⟩,
   ⟨6, 0o141430010341200340431001330210031420100421110, 0, 1, 4, 1, [], []⟩,
   ⟨6, 0o424330030141300210134003310110041410200443120, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o434330030141300410134003310110041410200443120, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o142410010331400340334002440310031440200133120, 0, 1, 1, 1, [], []⟩,
   ⟨6, 0o434210030141100410142003310110021310400112130, 0, 1, 4, 1, [], []⟩,
   ⟨6, 0o431340030143200410341001340210044320100321110, 0, 1, 3, 1, [], []⟩,
   ⟨6, 0o111430010341200140431001330210031420100421110, 0, 1, 4, 1, [], []⟩]

/-- The networks of the lemmas of part 0 are well formed and occur in no representation. -/
theorem dead0 : ∀ p ∈ lemmas0.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
