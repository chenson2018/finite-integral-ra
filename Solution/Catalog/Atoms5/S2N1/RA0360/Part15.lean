/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0360.Base
public import Solution.Catalog.Atoms5.S2N1.RA0360.Part12
public import Solution.Catalog.Atoms5.S2N1.RA0360.Part14

/-!
# The refutation of $360_{1316}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA360

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110200001120, 0, 1, 2, 3, [0o00000003214, 0o10300034102, 0o10300024103,
    0o20100031240], [0, 1, 2, 3]⟩,
   ⟨4, 0o211000020210000120100001110, 0, 1, 4, 3, [0o30100012340, 0o40300034120, 0o50300004213,
    0o60100032140], [0, 1, 2, 3]⟩,
   ⟨4, 0o311000040210000120100001110, 0, 1, 2, 1, [0o70300034021, 0o100100032140, 0o110200032401,
    0o120100032041], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas12.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (0, 2), (1, 5), (1, 6), (1, 9), (1, 7), (1, 8)])
    (imports :=
      [(5, 0o112200010111000110110002110400021130), (5, 0o311100040321000140210001220100011110),
       (5, 0o113100010142000110310004340200012120), (5, 0o214100020211000120110003110300011140),
       (5, 0o412100030313000140210002120100014110), (4, 0o434000030220000420100003210),
       (5, 0o214100020231000120410003430300011140), (5, 0o113100010211000120110004110200011120),
       (5, 0o313100040211000120110004110200011120), (5, 0o311100040212000120210001120100012110),
       (5, 0o312100040122000110210002220100012110)])
    (CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA360
