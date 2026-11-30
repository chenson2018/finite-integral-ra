/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0378.Base
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part8

/-!
# The refutation of $378_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA378

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o433000030210000420100004110, 0, 1, 2, 1, [0o00300004032, 0o10300004032, 0o20400040132,
    0o30300014032], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (1, 0), (1, 1)])
    (imports :=
      [(4, 0o211000020410000130400001130), (4, 0o241000020410000330400001130),
       (5, 0o213100020141000110420004330400011230), (5, 0o114200010242000120410003330400022130)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA378
