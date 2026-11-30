/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1844.Base
public import Solution.Catalog.Atoms5.S4N0.RA1844.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1844.Part6

/-!
# The refutation of $1844_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1844

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o311000030110000110100001110, 0, 1, 3, 4, [0o00300014032, 0o10200010432], [0, 1]⟩,
   ⟨4, 0o321000030110000210100001110, 0, 1, 4, 3, [0o20100032041, 0o30100002143, 0o40100023140],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 2), (1, 3)])
    (imports :=
      [(5, 0o411100040322000130110001210300012130), (5, 0o141100010311000430440001140300011430),
       (5, 0o312200030121000110410002240300021130), (4, 0o123000010320000230300003230),
       (5, 0o314100030231000120310004330400011140)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1844
