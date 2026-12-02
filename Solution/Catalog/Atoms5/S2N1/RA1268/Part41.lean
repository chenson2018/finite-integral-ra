/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1268.Base
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part40

/-!
# The refutation of $1268_{1316}$, part 41
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1268

open Cslib.RelationAlgebra

/-- The lemmas of part 41. -/
def lemmas41 : List CycleCode.ChunkLemma :=
  [⟨1, 0o0, 0, 0, 2, 2, [0o00100000010], [0]⟩]

/-- The networks of the lemmas of part 41 are well formed and occur in no representation. -/
theorem dead41 : ∀ p ∈ lemmas41.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas40.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(2, 0o200000020)])
    (CycleCode.dead_cons dead40 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1268
