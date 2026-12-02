/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1230.Base
public import Solution.Catalog.Atoms5.S2N1.RA1230.Part156

/-!
# The refutation of $1230_{1316}$, part 157
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1230

open Cslib.RelationAlgebra

/-- The lemmas of part 157. -/
def lemmas157 : List CycleCode.ChunkLemma :=
  [⟨4, 0o332000040410000430400002130, 0, 1, 3, 4, [0o00100031042, 0o10400041302, 0o20300004213,
    0o30300014320, 0o40100023041], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o233000020330000440400004430, 0, 1, 4, 2, [0o50000001234, 0o50000001324], [0, 1]⟩]

/-- The networks of the lemmas of part 157 are well formed and occur in no representation. -/
theorem dead157 : ∀ p ∈ lemmas157.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas156.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o321300040433000230310001440100044110), (5, 0o424100030443000230230003320100014410),
       (5, 0o313200040144000110440004330400023330), (5, 0o343400040234000320320004440100033210),
       (5, 0o414400030233000120330003440400034430), (5, 0o344400040442000330220003320400032230)])
    (CycleCode.dead_cons dead156 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1230
