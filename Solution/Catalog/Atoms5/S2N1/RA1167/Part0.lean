/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1167.Base

/-!
# The refutation of $1167_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1167

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o134220010431100430222003420220021220400212230, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o243220020342200340222004320220022220400222230, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o243220020342200340211004320110022110400221130, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o422330030222200220222002220220042220400422230, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o242240020132100310244002420320022340100313210, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o223420020423200230134004210430034430200223420, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o243210020342100340221004320210022220400111130, 0, 1, 1, 1, [], []⟩]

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

end RACatalog.S2N1.RA1167
