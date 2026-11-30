/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1885.Base
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part8

/-!
# The refutation of $1885_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1885

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o231000020210000320100001110, 0, 1, 1, 4, [0o00300004312, 0o10100003142, 0o20100031240],
    [0, 1, 2]⟩,
   ⟨4, 0o231000020310000330100001110, 0, 1, 1, 4, [0o30100003241, 0o40100031240], [0, 1]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (0, 1), (1, 1), (1, 2)])
    (imports :=
      [(5, 0o111100010342000130320001430200012220), (5, 0o111100010342000130420001440200012220),
       (5, 0o324100030241000220410004440100011110), (5, 0o111100010233000120330001330400013340),
       (5, 0o324100030341000230410004440100011110)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1885
