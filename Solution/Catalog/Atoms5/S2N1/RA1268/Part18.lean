/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1268.Base
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part17

/-!
# The refutation of $1268_{1316}$, part 18
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1268

open Cslib.RelationAlgebra

/-- The lemmas of part 18. -/
def lemmas18 : List CycleCode.ChunkLemma :=
  [⟨4, 0o222000020220000220200002220, 0, 1, 2, 3, [0o00000032014, 0o10300014320, 0o10300014230,
    0o20100013240], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 18 are well formed and occur in no representation. -/
theorem dead18 : ∀ p ∈ lemmas18.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (1, 0), (1, 1)])
    (imports :=
      [(5, 0o222200020222000220220002220400022230), (5, 0o422200030422000230220002220200022220),
       (5, 0o224200020232000220320003440200022220)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1268
