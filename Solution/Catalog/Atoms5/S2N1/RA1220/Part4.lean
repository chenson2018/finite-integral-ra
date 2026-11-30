/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1220.Base
public import Solution.Catalog.Atoms5.S2N1.RA1220.Part3

/-!
# The refutation of $1220_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1220

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010210000220200001120, 0, 1, 3, 3, [0o00000003214, 0o10300034210], [0, 1]⟩,
   ⟨4, 0o141000010410000330300001140, 0, 1, 3, 1, [0o20400043210, 0o30100031240], [0, 1]⟩,
   ⟨4, 0o243000020340000340100004310, 0, 1, 4, 3, [0o40100023041, 0o40100032140], [0, 1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8)])
    (imports :=
      [(5, 0o112300010121000110210002220400041130), (5, 0o212100020234000120210002420200013120),
       (5, 0o111400010141000110410001330300031140), (5, 0o412100030313000140210002120400014130),
       (5, 0o242300020344000340410002330300043140)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1220
