/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1875.Base
public import Solution.Catalog.Atoms5.S4N0.RA1875.Part11

/-!
# The refutation of $1875_{3013}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1875

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨4, 0o321000030210000220100001110, 0, 1, 1, 4, [0o00300034210, 0o10100032140], [0, 1]⟩,
   ⟨4, 0o231000020310000330100001110, 0, 1, 1, 4, [0o20300004132, 0o30100031240], [0, 1]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o232100020241000320210002420100011110), (5, 0o324100030241000220410004440100011110),
       (5, 0o111100010433000140330001330200013320), (5, 0o324100030341000230410004440100011110)])
    (CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1875
