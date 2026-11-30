/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2689.Base
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part12

/-!
# The refutation of $2689_{3013}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2689

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010420000140300001230, 0, 1, 4, 4, [0o00300004213, 0o10300014203, 0o20100001043,
    0o00100001043, 0o30100010342], [0, 1, 2, 3, 4, 2]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (0, 1), (1, 1)])
    (imports :=
      [(4, 0o341000030410000440100001110), (5, 0o443100040342000430210003420100012110),
       (4, 0o341000030410000440300001130), (5, 0o314400030142000110210004420400042140)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2689
