/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part21

/-!
# The refutation of $2690_{3013}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010300000130, 0, 1, 4, 4, [0o00100001032, 0o10100001230, 0o20100001032], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 0), (0, 0)])
    (imports :=
      [(4, 0o341000030410000440100001110), (4, 0o143000010210000420400003140),
       (4, 0o341000030410000440300001130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
