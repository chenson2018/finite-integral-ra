/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part39

/-!
# The refutation of $1267_{1316}$, part 40
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 40. -/
def lemmas40 : List CycleCode.ChunkLemma :=
  [⟨2, 0o200000020, 0, 1, 2, 2, [0o00200000210], [0]⟩]

/-- The networks of the lemmas of part 40 are well formed and occur in no representation. -/
theorem dead40 : ∀ p ∈ lemmas40.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas39.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o220000020200000220)])
    (CycleCode.dead_cons dead39 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
