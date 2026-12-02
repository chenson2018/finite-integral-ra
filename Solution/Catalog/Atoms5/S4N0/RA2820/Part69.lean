/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part63
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part66
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part67
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part68

/-!
# The refutation of $2820_{3013}$, part 69
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 69. -/
def lemmas69 : List CycleCode.ChunkLemma :=
  [⟨5, 0o414100040123000110320004230300013230, 0, 1, 4, 4, [0o00100003150, 0o00100002051], [0, 0,
    1, 1]⟩,
   ⟨5, 0o243300020431000440110003310300031130, 0, 1, 1, 4, [0o10300045312, 0o00100004351,
    0o20300035421, 0o30300045231, 0o40300035421], [0, 1, 2, 3, 4, 1]⟩,
   ⟨5, 0o343300030421000440110003210300031130, 0, 1, 1, 4, [0o50300305421, 0o10000012345,
    0o00100003154, 0o40100032154, 0o60100004351, 0o71100004352], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o311100030442000140440001440300012430, 0, 1, 3, 2, [0o100100001254, 0o110100020154,
    0o120500542103, 0o130200000514, 0o00300005120, 0o60200000531], [0, 1, 2, 0, 1, 3, 4, 4, 5,
    5]⟩]

/-- The networks of the lemmas of part 69 are well formed and occur in no representation. -/
theorem dead69 : ∀ p ∈ lemmas69.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas63.map (fun l => (l.n, l.code)),
       lemmas66.map (fun l => (l.n, l.code)),
       lemmas67.map (fun l => (l.n, l.code)),
       lemmas68.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (3, 2), (3, 0), (1, 1), (3, 1), (3, 3), (0, 0), (0, 1), (1, 7), (1, 6), (3, 4),
       (2, 1)])
    (imports :=
      [(4, 0o243000020430000440400003340), (6, 0o311310030123400110442001240340033430100142410),
       (6, 0o113130010224300120134003210430014340100334310),
       (5, 0o242300020324000430410002240300034130),
       (6, 0o113130010424300140134003210430014340100334310),
       (6, 0o133420010131300310124003310430041240100234310), (4, 0o323000030420000240400003240),
       (4, 0o244000020440000440200004420), (5, 0o343100030421000440110003210200011120),
       (5, 0o441100040331000430210001320300011130),
       (6, 0o412310040111300110444002140340031430200134420), (4, 0o331000030210000320100001110)])
    (CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead66 <|
      CycleCode.dead_cons dead67 <|
      CycleCode.dead_cons dead68 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
