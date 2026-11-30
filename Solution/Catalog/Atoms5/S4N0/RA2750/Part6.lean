/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2750.Base
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part5

/-!
# The refutation of $2750_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2750

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o114100010224000120230004220300014330, 0, 1, 4, 4, [0o00400451203, 0o10100000452,
    0o20100031450, 0o30500541203, 0o40100002054, 0o50300005304], [0, 1, 2, 1, 3, 4, 5, 2, 4]⟩,
   ⟨5, 0o114100010224000120240004220300014430, 0, 1, 4, 4, [0o60400451302, 0o70100000452,
    0o20100031450, 0o20100021450, 0o70100000453, 0o50300005204, 0o100100002450], [0, 1, 2, 1, 3,
    4, 5, 2, 6]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 2), (1, 0), (2, 1), (0, 3), (0, 1), (2, 2), (0, 7), (0, 4)])
    (imports :=
      [(6, 0o241110020414100440232001120320014330400112240), (4, 0o143000010310000430100003110),
       (5, 0o213400020443000140210003420400043140),
       (6, 0o244410020411100440232004120320041330400112240), (4, 0o341000030410000440300001130),
       (4, 0o341000030410000440100001110), (6, 0o241110020414100440232001120420014340400112240),
       (4, 0o144000010310000430100004110), (4, 0o134000010310000330400004140)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2750
