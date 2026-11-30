/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part10
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part12

/-!
# The refutation of $40_{83}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨4, 0o311000040120000220200002110, 0, 1, 4, 2, [0o00000012304, 0o10100001240], [0, 1, 1]⟩,
   ⟨4, 0o412000030410000230200001210, 0, 1, 4, 4, [0o20400040213], [0]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1)])
    (imports :=
      [(5, 0o222100010421000130110001120400022230), (4, 0o212000010320000240300001140),
       (5, 0o344400040211000310430003230200032410)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
