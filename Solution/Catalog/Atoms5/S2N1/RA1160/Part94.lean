/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1160.Base
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part93

/-!
# The refutation of $1160_{1316}$, part 94
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1160

open Cslib.RelationAlgebra

/-- The lemmas of part 94. -/
def lemmas94 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 1, 3, [0o00100000120], [0]⟩]

/-- The networks of the lemmas of part 94 are well formed and occur in no representation. -/
theorem dead94 : ∀ p ∈ lemmas94.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas93.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o410000030100000110)])
    (CycleCode.dead_cons dead93 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1160
