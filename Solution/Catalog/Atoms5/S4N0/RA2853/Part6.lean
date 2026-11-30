/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2853.Base
public import Solution.Catalog.Atoms5.S4N0.RA2853.Part5

/-!
# The refutation of $2853_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2853

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o424400040133000210330004330200043320, 0, 1, 1, 3, [0o00500543210], [0]⟩,
   ⟨5, 0o324300030441000240310004430200031120, 0, 1, 3, 3, [0o10500524130, 0o20500524130], [0,
    1]⟩,
   ⟨5, 0o414300040234000120330004330200034320, 0, 1, 3, 1, [0o30100123054], [0]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 6), (0, 7), (0, 8), (0, 9)])
    (imports :=
      [(6, 0o122310010424400240133002210330034330200143320),
       (6, 0o213430020234100120433003340420044340100313210),
       (6, 0o223430020234100220433003340420044340100313210),
       (6, 0o332140030232100320424002340330012230100414310)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2853
