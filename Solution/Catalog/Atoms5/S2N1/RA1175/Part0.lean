/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base

/-!
# The refutation of $1175_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o422330030222200220222002220220042220400422230, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o432330030222200420243002220220042320400424230, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o321320040143200210423001330240044220200224320, 0, 1, 2, 2, [], []⟩,
   ⟨5, 0o222200020222000220220002220400022230, 0, 1, 1, 2, [], []⟩,
   ⟨7, 0o243224020222230320244104220324022340320223240203413220, 0, 1, 2, 2, [], []⟩,
   ⟨7, 0o243223020242340320242304320221022320210242220404341130, 0, 1, 2, 2, [], []⟩]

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

end RACatalog.S2N1.RA1175
