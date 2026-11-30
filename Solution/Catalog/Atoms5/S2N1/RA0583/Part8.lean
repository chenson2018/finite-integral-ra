/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0583.Base
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part7

/-!
# The refutation of $583_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA583

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨4, 0o442000030420000330200002220, 0, 1, 4, 3, [0o01100001043, 0o01100001042], [0, 1, 0]⟩,
   ⟨4, 0o432000030420000430200002220, 0, 1, 1, 2, [0o10300034021, 0o20300004132], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (0, 1)])
    (imports :=
      [(4, 0o234000020320000440400003230), (5, 0o224300020122000210220003220400042230),
       (4, 0o243000020430000330400004430)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA583
