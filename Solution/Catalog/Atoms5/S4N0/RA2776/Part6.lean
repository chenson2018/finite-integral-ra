/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2776.Base
public import Solution.Catalog.Atoms5.S4N0.RA2776.Part5

/-!
# The refutation of $2776_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2776

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010200000120, 0, 1, 2, 3, [0o00300003102, 0o10100001032, 0o20100001032,
    0o30100001230], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(4, 0o321000030210000220100001110), (4, 0o231000020210000320200001120),
       (4, 0o231000020210000320300001130), (4, 0o132000010410000340200002120)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2776
