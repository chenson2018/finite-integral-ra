/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part4

/-!
# The refutation of $1803_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o322000030220000220200002220, 0, 1, 1, 4, [0o00000032014, 0o10000032014], [0, 1]⟩,
   ⟨4, 0o332000030320000330200002220, 0, 1, 4, 1, [0o20000030214, 0o30200032401], [0, 1]⟩,
   ⟨4, 0o332000030320000330300002230, 0, 1, 4, 1, [0o40000030214, 0o50300034120], [0, 1]⟩,
   ⟨4, 0o432000040320000330200002220, 0, 1, 4, 4, [0o60000031204, 0o60000021304], [0, 1]⟩,
   ⟨4, 0o442000040320000430200002220, 0, 1, 3, 1, [0o70000003124, 0o100000013204], [0, 1]⟩,
   ⟨4, 0o442000040220000420200002220, 0, 1, 3, 1, [0o110100023041, 0o120100023041], [0, 1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)])
    (imports :=
      [(5, 0o322200030222000220210002220400022140), (5, 0o322400030224000220210002220400044140),
       (5, 0o233200020224000320320003230100024210), (5, 0o342300030423000440410002240200033120),
       (5, 0o233200020234000320320003330100024210), (5, 0o433200040144000310330003430200024320),
       (5, 0o342400030324000430210002220400044140), (5, 0o222300020442000240310002430200032120),
       (5, 0o432100040423000340230002220300013330), (5, 0o422200040224000220320002230100024210),
       (5, 0o423200040234000220320003330100024210)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
