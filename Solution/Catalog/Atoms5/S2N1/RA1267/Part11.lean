/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part10

/-!
# The refutation of $1267_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o212300020123000110320002240300044240, 0, 1, 2, 2, [0o00100214350, 0o10400054301,
    0o10400053401], [0, 1, 2]⟩,
   ⟨5, 0o222200020222000220220002220200022220, 0, 1, 2, 3, [0o20000032015, 0o20100042053,
    0o30000124035, 0o20100043052, 0o30000134025, 0o30000143025, 0o40000143205], [0, 0, 1, 2, 3, 4,
    5, 6]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (0, 3), (1, 4), (1, 5)])
    (imports :=
      [(6, 0o311420040222300120223001220230032220200244420),
       (5, 0o322200040232000220320002440400022230), (5, 0o222200020222000220220002220400022230),
       (6, 0o222240020222200220223002220220022220300324240),
       (6, 0o222240020222300220223002220230022220200344420)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
