/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part0

/-!
# The refutation of $1175_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222200020234000220220002420200023220, 0, 1, 2, 3, [0o00000304215], [0]⟩,
   ⟨6, 0o424320030244200220324003340320043240200223220, 0, 1, 2, 2, [0o10200235641,
    0o10400265041], [0, 1]⟩,
   ⟨6, 0o432230030312400440324002140320022240200433220, 0, 1, 2, 2, [0o11400364150], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(6, 0o422330030222200220222002220220042220400422230),
       (6, 0o432330030222200420243002220220042320400424230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
