/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1222.Base
public import Solution.Catalog.Atoms5.S2N1.RA1222.Part6

/-!
# The refutation of $1222_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1222

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o242000020110000310100002110, 0, 1, 1, 4, [0o00100032041, 0o10100023041, 0o20300014230],
    [0, 1, 2]⟩,
   ⟨4, 0o131000010410000430200001120, 0, 1, 3, 1, [0o30100012340, 0o40400040213, 0o50300034210,
    0o60400042013], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)])
    (imports :=
      [(5, 0o223400020111000210110004110400031130), (5, 0o211100020244000120110001310400013130),
       (5, 0o313100040341000140210004320200011120), (5, 0o341200040111000310110001110400021130),
       (5, 0o411300030121000110410001230400041130), (5, 0o213100020214000120410004130200013120),
       (5, 0o241300020141000310210001320400041130)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1222
