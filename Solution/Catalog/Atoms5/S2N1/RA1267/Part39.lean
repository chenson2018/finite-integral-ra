/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part38

/-!
# The refutation of $1267_{1316}$, part 39
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 39. -/
def lemmas39 : List CycleCode.ChunkLemma :=
  [⟨3, 0o220000020200000220, 0, 1, 3, 4, [0o00000001203, 0o10100001032, 0o20100002130,
    0o30100001032], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 39 are well formed and occur in no representation. -/
theorem dead39 : ∀ p ∈ lemmas39.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas12.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 0), (1, 2)])
    (imports :=
      [(4, 0o223000020210000220300004140), (4, 0o232000020320000440200002220),
       (4, 0o232000020320000440400002230), (4, 0o232000020320000440300002240)])
    (CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
