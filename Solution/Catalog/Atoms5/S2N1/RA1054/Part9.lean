/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1054.Base
public import Solution.Catalog.Atoms5.S2N1.RA1054.Part8

/-!
# The refutation of $1054_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1054

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o411000030420000130100001210, 0, 1, 1, 3, [0o00100032140, 0o10100023140], [0, 1]⟩,
   ⟨4, 0o411000030320000140100001210, 0, 1, 2, 4, [0o20000003124, 0o30200012430], [0, 1]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o411100030442000130410001330100012110), (5, 0o344200040141000310410003330100021110),
       (5, 0o112200010143000110430002330200024420), (5, 0o431100030232000420320001440100012210)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1054
