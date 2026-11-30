/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part7

/-!
# The refutation of $1688_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o341440030414400440321001130320044230300441230, 0, 1, 2, 2, [0o00200503614,
    0o10300006351, 0o10300006341], [0, 1, 2, 1]⟩,
   ⟨6, 0o344440030444400440323004430210044220300443130, 0, 1, 2, 2, [0o00200502614,
    0o10300006251, 0o10300006241], [0, 1, 2, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 3)])
    (imports :=
      [(6, 0o441430040123400410324001230210043220400344140),
       (5, 0o214300020342000130420004440400032240)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
