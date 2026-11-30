/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1167.Base
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part0

/-!
# The refutation of $1167_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1167

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o242200020234000320220002420200023220, 0, 1, 4, 4, [0o00400351042, 0o10500531042], [0,
    1]⟩,
   ⟨5, 0o412200030122000110430002230200022420, 0, 1, 3, 3, [0o00500521043, 0o20300105243], [0,
    1]⟩,
   ⟨5, 0o222200020222000220220002220400022230, 0, 1, 1, 2, [], []⟩,
   ⟨5, 0o222200020234000220220002420200023220, 0, 1, 2, 3, [0o30000304215], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(6, 0o134220010431100430222003420220021220400212230),
       (6, 0o243220020342200340222004320220022220400222230),
       (6, 0o243220020342200340211004320110022110400221130),
       (6, 0o422330030222200220222002220220042220400422230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1167
