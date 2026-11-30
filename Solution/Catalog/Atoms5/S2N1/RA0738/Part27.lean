/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part19
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part24
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part26

/-!
# The refutation of $738_{1316}$, part 27
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 27. -/
def lemmas27 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010420000130300001240, 0, 1, 3, 3, [0o00100031042, 0o10100031042, 0o20100031042,
    0o30000002014], [0, 1, 2, 3, 3, 3]⟩,
   ⟨4, 0o142000010210000320300002140, 0, 1, 4, 3, [0o40100021043, 0o50000003014, 0o60100021043],
    [0, 1, 2, 1]⟩,
   ⟨4, 0o241000020410000330400001130, 0, 1, 4, 4, [0o70300034120, 0o70300024130, 0o100100003241],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 27 are well formed and occur in no representation. -/
theorem dead27 : ∀ p ∈ lemmas27.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas19.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (2, 2), (0, 0), (2, 3), (1, 0), (2, 4), (2, 5), (2, 6)])
    (imports :=
      [(5, 0o111100010343000140320001340100014210), (5, 0o112100010343000140320002340100014210),
       (5, 0o113100010343000140320004340100014210), (4, 0o243000020430000330400004430),
       (5, 0o211100020343000140420001330100014210), (4, 0o244000020440000330400003330),
       (5, 0o212100020343000140420002330100014210), (5, 0o342100040423000330340002240100014310),
       (5, 0o114300010234000120340003440400043330)])
    (CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
