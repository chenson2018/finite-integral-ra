/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1864.Base
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part13

/-!
# The refutation of $1864_{3013}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1864

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 2, 3, [0o00300003102, 0o10300003210], [0, 1]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(4, 0o321000030110000210100001110), (4, 0o432000040110000310100002110)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1864
