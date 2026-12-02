/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1260.Base
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part12

/-!
# The refutation of $1260_{1316}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1260

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨4, 0o222000020220000220400002230, 0, 1, 2, 3, [0o00300004320, 0o10000023014, 0o10000032014,
    0o20100003241], [0, 1, 2, 3]⟩,
   ⟨4, 0o242000020220000320400002230, 0, 1, 2, 3, [0o00300004320, 0o30200020413, 0o40000032014,
    0o50000032014], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)])
    (imports :=
      [(4, 0o222000020220000220200002220), (5, 0o222200020223000220320002240400024230),
       (5, 0o222300020232000220320002440300042240), (5, 0o222200020232000220330002440300022440),
       (5, 0o224200020223000220320003240400024230), (5, 0o224400020223000220320003240400034230)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1260
