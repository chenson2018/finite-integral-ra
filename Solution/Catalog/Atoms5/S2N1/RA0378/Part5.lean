/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0378.Base
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part4

/-!
# The refutation of $378_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA378

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o212210020212100120211002120110022110100111110, 0, 1, 3, 3, [0o00100004160,
    0o00100005160, 0o10100043260, 0o00100002560, 0o00100003460, 0o20100005160, 0o20100004160], [0,
    0, 0, 1, 2, 3, 1, 4, 3, 0, 0, 1, 3, 3, 1, 3, 0, 5, 5, 5, 0, 0, 0, 1, 4, 4, 4, 1, 6, 6, 5, 0,
    0, 5, 1, 6, 5]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 1), (0, 1)])
    (imports :=
      [(4, 0o211000020410000130400001130), (5, 0o212100020211000120110002110400011130),
       (4, 0o241000020410000330400001130)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA378
