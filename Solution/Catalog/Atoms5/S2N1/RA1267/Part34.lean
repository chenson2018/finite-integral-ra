/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part33

/-!
# The refutation of $1267_{1316}$, part 34
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 34. -/
def lemmas34 : List CycleCode.ChunkLemma :=
  [⟨5, 0o114200010223000120230003220200024420, 0, 1, 2, 2, [0o00300005321, 0o10500523041,
    0o20400051204, 0o10500532041, 0o20400051304], [0, 0, 1, 2, 3, 4]⟩,
   ⟨5, 0o212300020123000110320002240400044230, 0, 1, 2, 2, [0o00300005431, 0o30200123540,
    0o30200124530], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 34 are well formed and occur in no representation. -/
theorem dead34 : ∀ p ∈ lemmas34.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 5), (0, 2), (2, 7)])
    (imports :=
      [(4, 0o222000020220000220200002220), (6, 0o232420020231200420312002440220031120400222230),
       (5, 0o222300020223000220310002240200044120),
       (6, 0o422240030141200210223002320320021240300324240)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
