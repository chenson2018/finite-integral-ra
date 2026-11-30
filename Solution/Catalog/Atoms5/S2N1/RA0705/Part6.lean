/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0705.Base
public import Solution.Catalog.Atoms5.S2N1.RA0705.Part5

/-!
# The refutation of $705_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA705

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 3, 2, [0o00100001230, 0o10200001320], [0, 1]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o221000020110000210400001130), (4, 0o221000020340000240100001310)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA705
