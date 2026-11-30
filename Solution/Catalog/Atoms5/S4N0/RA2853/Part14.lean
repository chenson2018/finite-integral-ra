/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2853.Base
public import Solution.Catalog.Atoms5.S4N0.RA2853.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2853.Part13

/-!
# The refutation of $2853_{3013}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2853

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨4, 0o232000020320000330100002210, 0, 1, 4, 4, [0o00000010324, 0o10100013240, 0o10100012340,
    0o20100003241], [0, 1, 2, 3]⟩,
   ⟨4, 0o232000020330000330200002320, 0, 1, 3, 1, [0o30200012403, 0o40100032041], [0, 1]⟩,
   ⟨4, 0o213000020310000130200003120, 0, 1, 3, 3, [0o50100021340], [0]⟩,
   ⟨4, 0o214000020310000130200004120, 0, 1, 3, 3, [0o60200012403], [0]⟩,
   ⟨4, 0o411000040330000130200001320, 0, 1, 1, 3, [0o70200002413], [0]⟩,
   ⟨4, 0o344000030420000440300004230, 0, 1, 2, 3, [0o100000032104, 0o110200001423,
    0o120300024031], [0, 1, 2]⟩,
   ⟨4, 0o233000020330000330100003310, 0, 1, 1, 4, [0o130100032140, 0o140400041032], [0, 1]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 1), (1, 2), (1, 7), (1, 8), (1, 10), (1, 11), (1, 12), (1, 16), (1, 17),
       (1, 18), (1, 19), (1, 20)])
    (imports :=
      [(5, 0o133400010224000320210003220100044110), (5, 0o334100030242000320120004410400012240),
       (5, 0o224100020243000220430004440400013340), (5, 0o312300030232000120320002330200032220),
       (5, 0o223300020323000230320003230100033210), (5, 0o322100030132000210230002320300012330),
       (5, 0o332100030212000320320002130400012240), (5, 0o312100030234000120340002330100014410),
       (5, 0o344400030421000440330004230200041320), (5, 0o322400030344000230210002420300044130),
       (5, 0o223400020243000220430003440400043340), (5, 0o232300020323000330410002240100033110),
       (5, 0o414400040133000110330004330200043320)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2853
