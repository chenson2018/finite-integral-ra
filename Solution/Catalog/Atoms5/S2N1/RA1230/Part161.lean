/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1230.Base
public import Solution.Catalog.Atoms5.S2N1.RA1230.Part160

/-!
# The refutation of $1230_{1316}$, part 161
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1230

open Cslib.RelationAlgebra

/-- The lemmas of part 161. -/
def lemmas161 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000030210000220100001110, 0, 1, 1, 3, [0o00200031420, 0o10200031420, 0o20400043120],
    [0, 1, 2]⟩,
   ⟨4, 0o341000040210000320100001110, 0, 1, 1, 3, [0o10100012340, 0o20100031240, 0o30300034210],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 161 are well formed and occur in no representation. -/
theorem dead161 : ∀ p ∈ lemmas161.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas160.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o224100020421000230210003220100011110), (5, 0o234100020421000430210003220100011110),
       (5, 0o434100030241000420210003320100011110), (5, 0o234100020431000430210003420100011110)])
    (CycleCode.dead_cons dead160 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1230
