/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1168.Base
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part28

/-!
# The refutation of $1168_{1316}$, part 29
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1168

open Cslib.RelationAlgebra

/-- The lemmas of part 29. -/
def lemmas29 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010210000120100001110, 0, 1, 2, 3, [0o00100031042, 0o10300034210, 0o21100023041,
    0o30300004123, 0o40300034210, 0o41300034120], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o131000010210000420100001110, 0, 1, 2, 4, [0o10100031042, 0o50100001043, 0o60100032041],
    [0, 1, 2, 1]⟩]

/-- The networks of the lemmas of part 29 are well formed and occur in no representation. -/
theorem dead29 : ∀ p ∈ lemmas29.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 3), (1, 2), (1, 1), (1, 4), (0, 1), (1, 5)])
    (imports :=
      [(5, 0o111100010142000110210001320100012110), (5, 0o311100040132000110210001420100012110),
       (5, 0o111200010131000110210001420400021130), (5, 0o211100020341000140210001320100011110),
       (5, 0o311100040432000130210001420100012110), (4, 0o134000010210000420400003130),
       (5, 0o111300010142000110210001320400042130)])
    (CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1168
