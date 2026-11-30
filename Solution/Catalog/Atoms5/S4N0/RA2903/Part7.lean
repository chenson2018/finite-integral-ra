/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2903.Base
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part6

/-!
# The refutation of $2903_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2903

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o411000040110000110200001120, 0, 1, 2, 2, [0o01300004102, 0o01300004103, 0o10100010342,
    0o20100031042, 0o20100021043, 0o30100031042, 0o30100021043, 0o40100013240], [0, 0, 0, 0, 1, 2,
    3, 1, 4, 5, 1, 6, 7]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 2), (1, 3), (1, 4), (1, 5)])
    (imports :=
      [(4, 0o441000040410000440100001110), (5, 0o212100020121000110240002220200011420),
       (5, 0o113400010221000120210003220200041120), (5, 0o114400010221000120210004220300041130),
       (5, 0o112200010441000140410002440200021120)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2903
