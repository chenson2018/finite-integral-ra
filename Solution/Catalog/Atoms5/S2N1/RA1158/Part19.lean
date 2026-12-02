/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1158.Base
public import Solution.Catalog.Atoms5.S2N1.RA1158.Part14
public import Solution.Catalog.Atoms5.S2N1.RA1158.Part18

/-!
# The refutation of $1158_{1316}$, part 19
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1158

open Cslib.RelationAlgebra

/-- The lemmas of part 19. -/
def lemmas19 : List CycleCode.ChunkLemma :=
  [⟨4, 0o222000020220000220400002230, 0, 1, 1, 3, [0o00100013240, 0o10100021340, 0o10100031240],
    [0, 1, 2]⟩,
   ⟨4, 0o222000020220000220200002220, 0, 1, 3, 3, [0o20300004213, 0o20300004312, 0o30400043210],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 19 are well formed and occur in no representation. -/
theorem dead19 : ∀ p ∈ lemmas19.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas14.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (1, 2), (1, 6), (0, 0)])
    (imports :=
      [(5, 0o224400020222000220220003220100032210), (5, 0o222200020244000220320002340100023210),
       (5, 0o322200040132000210220002420200022220), (5, 0o223400020222000220220004220200032220)])
    (CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1158
