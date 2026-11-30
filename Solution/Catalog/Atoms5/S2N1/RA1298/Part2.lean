/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1298.Base
public import Solution.Catalog.Atoms5.S2N1.RA1298.Part1

/-!
# The refutation of $1298_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1298

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o343000040110000310400004130, 0, 1, 1, 2, [0o00000020314, 0o10000020314, 0o20300034120,
    0o30000002314, 0o40000030214], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o334000040210000420300003140, 0, 1, 1, 1, [0o50000021304, 0o60000021304, 0o21100032140,
    0o70000012304, 0o100000012304], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2), (0, 3), (0, 0), (0, 4), (0, 6), (0, 8), (0, 5), (0, 7)])
    (imports :=
      [(5, 0o141300010431000330410001430200041120), (5, 0o141300010431000330420001430200041220),
       (5, 0o443300030241000320140004310100041310), (5, 0o143100010414000330410004130200013120),
       (5, 0o334200040131000410140003410200021320), (5, 0o241300020431000330410001430100041110),
       (5, 0o241300020431000330420001430100041210), (5, 0o243100020414000330410004130100013110),
       (5, 0o243100020414000330420004130100013210)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1298
