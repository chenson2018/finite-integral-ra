/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0724.Base
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part6

/-!
# The refutation of $724_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA724

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o411000030110000110100001110, 0, 1, 2, 3, [0o00400041032, 0o10400041032, 0o20400041032],
    [0, 1, 2]⟩,
   ⟨4, 0o141000010310000340100001110, 0, 1, 4, 4, [0o30100001243, 0o40100021043, 0o50100003240],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (0, 1)])
    (imports :=
      [(5, 0o322200040111000210110002110400021130), (5, 0o322400040111000210110002110400031130),
       (5, 0o324400040111000210110003110400031130), (5, 0o114100010433000130110003410400014130),
       (5, 0o313100040133000110410004430200014120), (4, 0o131000010310000440300001140)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA724
