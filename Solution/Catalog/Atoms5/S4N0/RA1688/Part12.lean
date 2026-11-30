/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part11

/-!
# The refutation of $1688_{3013}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨6, 0o312240030212400120342002130420022440100442210, 0, 1, 2, 3, [0o00000005416,
    0o10200005620, 0o10200004630], [0, 1, 2, 1]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(5, 0o441200040321000430210001220300021130), (4, 0o224000020420000240200004220)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
