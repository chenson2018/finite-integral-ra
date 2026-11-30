/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2937.Base
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part6

/-!
# The refutation of $2937_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2937

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o441000040310000430300001130, 0, 1, 3, 3, [0o00000003214, 0o10000020314, 0o20300004231],
    [0, 1, 2]⟩,
   ⟨4, 0o441000040410000440300001130, 0, 1, 3, 3, [0o30000003214, 0o40300004132], [0, 1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 0), (1, 2), (1, 3)])
    (imports :=
      [(5, 0o113300010442000140320003430300032230), (5, 0o143300010133000410420003340300033230),
       (4, 0o343000030430000440400003340), (5, 0o113300010442000140420003440300032230),
       (5, 0o331100030344000330440001440400014440)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2937
