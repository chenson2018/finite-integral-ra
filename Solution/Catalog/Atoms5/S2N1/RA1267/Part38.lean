/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part37

/-!
# The refutation of $1267_{1316}$, part 38
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 38. -/
def lemmas38 : List CycleCode.ChunkLemma :=
  [⟨4, 0o223000020210000220300004140, 0, 1, 2, 2, [0o00100031240, 0o10000030214, 0o20100023140],
    [0, 1, 2]⟩,
   ⟨4, 0o232000020320000440200002220, 0, 1, 2, 2, [0o30300004320, 0o40300034012, 0o40300024013],
    [0, 1, 2]⟩,
   ⟨4, 0o232000020320000440300002240, 0, 1, 2, 2, [0o30300004320, 0o50400043210, 0o50400042310],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 38 are well formed and occur in no representation. -/
theorem dead38 : ∀ p ∈ lemmas38.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (2, 0), (2, 1), (1, 0), (2, 2), (2, 3)])
    (imports :=
      [(5, 0o222300020223000220310002240200044120), (5, 0o322400040142000210230002320200032420),
       (5, 0o224100020223000220230003220200014420), (4, 0o222000020220000220200002220),
       (5, 0o423200030222000220220004220400022230), (5, 0o322200040232000220320002440300022240)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
