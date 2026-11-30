/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1650.Base
public import Solution.Catalog.Atoms5.S4N0.RA1650.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1650.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1650.Part7

/-!
# The refutation of $1650_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1650

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨4, 0o332000030320000330100002210, 0, 1, 3, 4, [0o00200031402], [0]⟩,
   ⟨4, 0o122000010220000220100002210, 0, 1, 2, 3, [0o10000032104, 0o20000032104, 0o20000023104],
    [0, 1, 2]⟩,
   ⟨4, 0o232000020240000320200002420, 0, 1, 3, 3, [0o30100003041, 0o40200030412], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 16), (2, 9), (1, 0), (2, 10)])
    (imports :=
      [(5, 0o312300030413000140310002130200033120), (5, 0o122100010221000220130002210200011320),
       (5, 0o122300010221000220130002210200031320), (4, 0o223000020320000230300003230),
       (5, 0o233200020324000330310003230200024120)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1650
