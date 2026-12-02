/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part52
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part55

/-!
# The refutation of $2820_{3013}$, part 56
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 56. -/
def lemmas56 : List CycleCode.ChunkLemma :=
  [⟨5, 0o314300030142000110320004430400032240, 0, 1, 4, 4, [0o00400453021, 0o10400053421,
    0o21400051430, 0o30300145302], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 56 are well formed and occur in no representation. -/
theorem dead56 : ∀ p ∈ lemmas56.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas55.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 2), (2, 3), (0, 0), (1, 2)])
    (imports :=
      [(6, 0o233140020341400330214003420240011120300444430),
       (6, 0o423240040421400240314003230140021110300444430),
       (5, 0o444400040444000440220004420300044230),
       (6, 0o444430040233100420344004330210043420200314120)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead55 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
