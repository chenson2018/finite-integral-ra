/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2937.Base
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part3

/-!
# The refutation of $2937_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2937

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o343000030430000440400003340, 0, 1, 1, 4, [0o00400043210, 0o10200032410], [0, 1]⟩,
   ⟨4, 0o344000030440000440100004410, 0, 1, 3, 4, [0o20400041032, 0o20400041023, 0o30300004132],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 3), (1, 4)])
    (imports :=
      [(5, 0o334100030343000330430004440400013340), (5, 0o344300030443000440410004440400033140),
       (5, 0o434100040144000310440004440300014430), (5, 0o314400030444000140440004440300044430)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2937
