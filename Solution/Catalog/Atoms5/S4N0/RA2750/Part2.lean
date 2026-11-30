/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2750.Base
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part1

/-!
# The refutation of $2750_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2750

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o134000010310000330100004110, 0, 1, 2, 3, [], []⟩,
   ⟨4, 0o341000030410000440100001110, 0, 1, 1, 2, [0o00200003421], [0]⟩,
   ⟨4, 0o143000010310000430100003110, 0, 1, 2, 3, [0o10300004213], [0]⟩,
   ⟨4, 0o341000030410000440300001130, 0, 1, 1, 2, [0o20400043012], [0]⟩,
   ⟨4, 0o134000010310000330400004140, 0, 1, 2, 3, [], []⟩,
   ⟨4, 0o123000010320000230100003210, 0, 1, 3, 3, [], []⟩,
   ⟨4, 0o341000030410000440400001140, 0, 1, 1, 2, [0o30100001342], [0]⟩,
   ⟨4, 0o144000010310000430100004110, 0, 1, 2, 3, [0o40300004213], [0]⟩,
   ⟨4, 0o141000010340000430100001410, 0, 1, 2, 3, [0o50200002431], [0]⟩,
   ⟨4, 0o141000010340000430400001440, 0, 1, 2, 3, [0o60300004213], [0]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)])
    (imports :=
      [(5, 0o111100010434000140420001340400014240), (5, 0o211300020134000110310001330400034140),
       (5, 0o412400040143000110310002430400043140), (5, 0o411100040424000140430001240400014340),
       (5, 0o211400020134000110310001330400044140), (5, 0o421100040113000210430001140400013340),
       (5, 0o244100020134000410310004330400014140)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2750
