/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0706.Base
public import Solution.Catalog.Atoms5.S2N1.RA0706.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0706.Part6

/-!
# The refutation of $706_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA706

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o231000020310000440100001110, 0, 1, 3, 3, [0o00300034120, 0o00300024130, 0o10100003241],
    [0, 1, 2]⟩,
   ⟨4, 0o231000020310000440200001120, 0, 1, 4, 3, [0o20300034120, 0o20300024130, 0o30000003214],
    [0, 1, 2]⟩,
   ⟨4, 0o344000040110000310200003120, 0, 1, 4, 3, [0o40400041032, 0o10100001043, 0o50400041032,
    0o60400041032, 0o70000021034, 0o100000010234], [0, 1, 2, 3, 4, 5, 1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1), (0, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)])
    (imports :=
      [(5, 0o432100030324000440410002230100013110), (4, 0o243000020430000330300004440),
       (5, 0o332100040323000440420002230100014210), (4, 0o233000020330000440400004430),
       (5, 0o331100040231000420310001440300011140), (5, 0o331200040231000420310001440300021140),
       (5, 0o334200040231000420310003440300021140), (5, 0o114300010234000120340003440100043310),
       (5, 0o213400020134000110430004430300033440)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA706
