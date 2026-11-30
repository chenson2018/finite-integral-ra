/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2750.Base
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part4

/-!
# The refutation of $2750_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2750

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o241110020414100440232001120320014330400112240, 0, 1, 3, 4, [0o00200010643,
    0o10100001562, 0o20300006412, 0o30100003561, 0o40300006015, 0o20100002165, 0o50300006014,
    0o50100002165], [0, 1, 2, 3, 1, 4, 5, 6, 0, 4, 5, 7, 4, 5, 3, 4, 5]⟩,
   ⟨6, 0o244410020411100440232004120320041330400112240, 0, 1, 3, 4, [0o00200010652,
    0o10100001462, 0o50300006015, 0o60300006214, 0o30100003461, 0o40300006014, 0o00200010653,
    0o20100002164, 0o50100002164], [0, 1, 1, 2, 3, 4, 1, 1, 5, 5, 6, 7, 7, 2, 8, 5, 5, 4, 7, 7]⟩,
   ⟨6, 0o241110020414100440232001120420014340400112240, 0, 1, 3, 4, [0o00200010643,
    0o60100001562, 0o50300006412, 0o30100003561, 0o40300006015, 0o50300006014, 0o70100000561,
    0o100100005061], [0, 1, 2, 3, 1, 4, 5, 5, 0, 4, 6, 7, 4, 5, 3, 4, 6]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 2), (0, 3), (1, 0), (0, 1), (0, 6), (0, 7), (0, 4), (0, 9)])
    (imports :=
      [(5, 0o444300040312000430210004120400032140), (4, 0o143000010310000430100003110),
       (4, 0o341000030410000440300001130), (5, 0o213400020443000140210003420400043140),
       (4, 0o341000030410000440100001110), (4, 0o341000030410000440400001140),
       (4, 0o144000010310000430100004110), (4, 0o134000010310000330400004140),
       (4, 0o141000010340000430400001440)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2750
