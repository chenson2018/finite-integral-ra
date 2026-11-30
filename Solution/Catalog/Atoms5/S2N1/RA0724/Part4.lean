/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0724.Base
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part3

/-!
# The refutation of $724_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA724

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o131000010310000440400001130, 0, 1, 4, 4, [0o00000031204, 0o10300024013, 0o10300034012,
    0o20100030241], [0, 1, 2, 3]⟩,
   ⟨4, 0o131000010310000440300001140, 0, 1, 4, 1, [0o30400043210, 0o40100013240], [0, 1]⟩,
   ⟨4, 0o121000010210000220200001120, 0, 1, 4, 1, [0o50100031240, 0o60100013240, 0o60100012340,
    0o70100030241], [0, 1, 2, 3]⟩,
   ⟨4, 0o232000020310000440400002130, 0, 1, 4, 4, [0o100100001342, 0o110400043012], [0, 1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (1, 3), (0, 0), (1, 4), (1, 5), (1, 8), (1, 9), (1, 10), (1, 15), (1, 16)])
    (imports :=
      [(5, 0o311100040443000130110001310400014130), (5, 0o113100010344000140310004340400013130),
       (5, 0o113300010143000110330004340400044430), (5, 0o111300010131000110310001440300041140),
       (5, 0o441300030121000310210001220300041140), (5, 0o212100020212000120210002120300012140),
       (5, 0o221200020131000210210001420300021140), (5, 0o113200010142000110320004340100022210),
       (5, 0o324100040434000230420003430100013210), (5, 0o134400010232000420310003440400032130)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA724
