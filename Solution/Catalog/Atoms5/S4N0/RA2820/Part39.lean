/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part38

/-!
# The refutation of $2820_{3013}$, part 39
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 39. -/
def lemmas39 : List CycleCode.ChunkLemma :=
  [⟨5, 0o312100030244000120440002440200014420, 0, 1, 3, 2, [0o00500501243, 0o10500542031,
    0o20000001235, 0o20000001325, 0o30400050132], [0, 1, 2, 3, 3, 3, 4, 4]⟩]

/-- The networks of the lemmas of part 39 are well formed and occur in no representation. -/
theorem dead39 : ∀ p ∈ lemmas39.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 3), (1, 2), (0, 0), (0, 1)])
    (imports :=
      [(6, 0o321210030241400220424001440120021210300144230),
       (6, 0o313120030113200110424003140420013240400224240),
       (5, 0o244300020442000440210004420400032140), (5, 0o324400030244000220440004440200044420)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
