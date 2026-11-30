/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2750.Base
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part3

/-!
# The refutation of $2750_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2750

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o213400020443000140210003420400043140, 0, 1, 1, 1, [0o00000004105, 0o00000003015,
    0o10100004251, 0o20300005230, 0o30000032415, 0o40200001540, 0o40200000531], [0, 1, 1, 2, 0, 3,
    3, 0, 1, 1, 4, 0, 5, 6]⟩,
   ⟨5, 0o444300040312000430210004120400032140, 0, 1, 1, 1, [0o00000004015, 0o50000304215,
    0o40200000541], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 5), (0, 3), (1, 0), (0, 4), (1, 1)])
    (imports :=
      [(4, 0o341000030410000440100001110), (4, 0o123000010320000230100003210),
       (4, 0o341000030410000440300001130), (6, 0o314410030424200140124004210320044230100124210),
       (4, 0o134000010310000330400004140), (6, 0o243140020314100430442003140240014420100412410)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2750
