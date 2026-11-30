/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2750.Base
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part6

/-!
# The refutation of $2750_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2750

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o241000020310000430100001110, 0, 1, 4, 3, [0o00300004210, 0o10100003241], [0, 0, 1]⟩,
   ⟨4, 0o241000020410000440100001110, 0, 1, 4, 3, [0o20200002410, 0o30100003241, 0o20200003410,
    0o40100000142], [0, 0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (0, 8), (1, 1), (0, 9)])
    (imports :=
      [(4, 0o134000010310000330100004110), (5, 0o114100010224000120230004220300014330),
       (4, 0o141000010340000430100001410), (5, 0o114100010224000120240004220300014430),
       (4, 0o141000010340000430400001440)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2750
