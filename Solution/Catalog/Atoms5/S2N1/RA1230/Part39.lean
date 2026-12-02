/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1230.Base
public import Solution.Catalog.Atoms5.S2N1.RA1230.Part25

/-!
# The refutation of $1230_{1316}$, part 39
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1230

open Cslib.RelationAlgebra

/-- The lemmas of part 39. -/
def lemmas39 : List CycleCode.ChunkLemma :=
  [⟨6, 0o444330030233300320433003430310044440100444110, 0, 1, 3, 3, [0o00202510634], [0]⟩]

/-- The networks of the lemmas of part 39 are well formed and occur in no representation. -/
theorem dead39 : ∀ p ∈ lemmas39.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas25.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 77)])
    (imports :=
      [(7, 0o331234040333440440144401410344024340420433330203333220)])
    (CycleCode.dead_cons dead25 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1230
