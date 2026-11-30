/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1204.Base
public import Solution.Catalog.Atoms5.S2N1.RA1204.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1204.Part4

/-!
# The refutation of $1204_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1204

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o411000030110000110100001110, 0, 1, 1, 3, [0o00300034210, 0o10000003214, 0o20300034210],
    [0, 1, 2]⟩,
   ⟨4, 0o111000010340000140100001310, 0, 1, 3, 1, [0o20400042013, 0o30100003140], [0, 1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1), (0, 1)])
    (imports :=
      [(5, 0o141100010131000310110001410100011110), (4, 0o413000030110000110400004130),
       (5, 0o341100040431000330110001410100011110), (4, 0o131000010110000410400001130)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1204
