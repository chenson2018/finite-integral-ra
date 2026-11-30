/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1017.Base

/-!
# The refutation of $1017_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1017

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o134210010414400430142003110110023310400132130, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o443120030434100330341004440210013320100211110, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o111340010431200130341001440210041320100321110, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o131340010431200430341001440210041320100321110, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o434330030342100440142003310110042310400412130, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o314130040143200110341003340210014320100421110, 0, 1, 1, 3, [], []⟩]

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

end RACatalog.S2N1.RA1017
