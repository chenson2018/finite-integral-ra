/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part59
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part62

/-!
# The refutation of $2820_{3013}$, part 63
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 63. -/
def lemmas63 : List CycleCode.ChunkLemma :=
  [⟨4, 0o323000030420000240400003240, 0, 1, 4, 4, [0o00200001423, 0o10400041320, 0o20300014320],
    [0, 1, 2]⟩,
   ⟨4, 0o244000020440000440200004420, 0, 1, 3, 4, [0o30200030412, 0o40300004132], [0, 1]⟩,
   ⟨4, 0o444000040440000440200004420, 0, 1, 1, 4, [0o50000032014, 0o50000023014], [0, 1]⟩]

/-- The networks of the lemmas of part 63 are well formed and occur in no representation. -/
theorem dead63 : ∀ p ∈ lemmas63.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas59.map (fun l => (l.n, l.code)),
       lemmas62.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 5), (0, 1), (1, 9)])
    (imports :=
      [(5, 0o442300040442000440310002430300032130), (5, 0o414400040244000120330004430200044320),
       (5, 0o424400040444000240330004430200044320), (5, 0o424200040324000230420004240400024240),
       (5, 0o324400030444000240440004440200044420), (5, 0o444300040442000440210004420400032140)])
    (CycleCode.dead_cons dead59 <|
      CycleCode.dead_cons dead62 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
