/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part7
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part11
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part12

/-!
# The refutation of $1854_{3013}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨5, 0o444400040444000440440004440400044440, 0, 1, 1, 2, [0o00000432105, 0o10000321045,
    0o10000421035, 0o20000024315, 0o10000431025, 0o20000034215, 0o20000043215, 0o30100043251], [0,
    1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 12), (3, 17), (2, 1), (0, 0)])
    (imports :=
      [(6, 0o444420040444200440442004440420044440100222210),
       (6, 0o444420040444200440442004440410044440400222140),
       (5, 0o444200040444000440440004440200024420), (5, 0o444400040444000440440004440200044420)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
