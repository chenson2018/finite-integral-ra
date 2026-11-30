/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part1

/-!
# The refutation of $1688_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o232000020240000320200002420, 0, 1, 3, 3, [0o00000021304], [0]⟩,
   ⟨4, 0o424000040420000240200004220, 0, 1, 2, 2, [0o10000021304, 0o20100032140, 0o20100023041],
    [0, 1, 2]⟩,
   ⟨4, 0o422000040220000220200002220, 0, 1, 2, 3, [0o30100032041], [0]⟩,
   ⟨4, 0o322000030220000220300002230, 0, 1, 1, 2, [0o40000031204], [0]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 5)])
    (imports :=
      [(5, 0o224100020323000230210004220300013130), (5, 0o442200040222000420420002240200022220),
       (5, 0o424400040422000240220004220200042220), (5, 0o422200040222000220220002220300022230),
       (5, 0o232400020232000320240002320100042410)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
