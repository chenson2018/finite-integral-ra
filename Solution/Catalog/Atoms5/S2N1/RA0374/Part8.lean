/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0374.Base
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part7

/-!
# The refutation of $374_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA374

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010210000120100001110, 0, 1, 4, 4, [0o00300004123, 0o10300034120, 0o20300034120],
    [0, 1, 2]⟩,
   ⟨4, 0o121000010210000220100001110, 0, 1, 4, 4, [0o30300034120], [0]⟩,
   ⟨4, 0o131000010210000420100001110, 0, 1, 4, 4, [0o40100002143, 0o50200020413], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o411100030431000130210001420100011110), (5, 0o311100040433000130210001420100014110),
       (5, 0o411100030433000130210001420100014110), (5, 0o421100030433000230210001420100014110),
       (5, 0o114100010241000120340003340100011310), (5, 0o142100010411000330440002130400011330)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA374
