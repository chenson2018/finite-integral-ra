/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part49

/-!
# The refutation of $2820_{3013}$, part 50
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 50. -/
def lemmas50 : List CycleCode.ChunkLemma :=
  [⟨5, 0o134300010123000310210004220200033120, 0, 1, 4, 4, [0o00300235104, 0o11400350214,
    0o21300025314], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 50 are well formed and occur in no representation. -/
theorem dead50 : ∀ p ∈ lemmas50.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 3), (0, 19), (0, 15)])
    (imports :=
      [(6, 0o112130010423100140442002240240013420300312430),
       (6, 0o121310010424300240132001210320034330400132240),
       (6, 0o142320010213200420443002140310033430400223140)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
