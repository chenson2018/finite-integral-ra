/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part20
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part31
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part33

/-!
# The refutation of $1854_{3013}$, part 34
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 34. -/
def lemmas34 : List CycleCode.ChunkLemma :=
  [⟨4, 0o344000030440000440200004420, 0, 1, 1, 2, [0o00000003214, 0o10100032140], [0, 1]⟩,
   ⟨4, 0o443000040430000440400003340, 0, 1, 2, 1, [0o20000032014, 0o30200032401], [0, 1]⟩,
   ⟨4, 0o344000030440000440300004430, 0, 1, 1, 2, [0o40000032104, 0o50000032104], [0, 1]⟩,
   ⟨4, 0o122000010310000230300002130, 0, 1, 4, 3, [0o60000030214, 0o70400040213, 0o100400040213],
    [0, 1, 2]⟩,
   ⟨4, 0o342000030420000440400002240, 0, 1, 4, 1, [0o110000003214, 0o120100032041], [0, 1]⟩,
   ⟨4, 0o442000040420000440400002240, 0, 1, 4, 3, [0o130200012430, 0o130200013420,
    0o140300004132], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 34 are well formed and occur in no representation. -/
theorem dead34 : ∀ p ∈ lemmas34.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas20.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (2, 2), (2, 4), (2, 5), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 13), (0, 1),
       (2, 16), (1, 0)])
    (imports :=
      [(5, 0o442100040342000430420002440200012220), (5, 0o344400030444000440220004420100044210),
       (5, 0o434200040342000330420004440100022210), (5, 0o433400040334000330210003320400044140),
       (5, 0o344200030442000440320004430100022210), (5, 0o344400030444000440320004430100044210),
       (5, 0o212100020134000110320002330300014230), (5, 0o423200040132000210310003330200022120),
       (5, 0o443200040132000410310003330200022120), (5, 0o224400020342000230420004440100042210),
       (5, 0o324400030244000220440004440100044410), (5, 0o434400040142000310440004440200042420),
       (4, 0o344000030440000440400004440)])
    (CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
