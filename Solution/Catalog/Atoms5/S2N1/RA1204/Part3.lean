/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1204.Base
public import Solution.Catalog.Atoms5.S2N1.RA1204.Part2

/-!
# The refutation of $1204_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1204

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o411110030111100110411001130110011110400111130, 0, 1, 1, 3, [0o00300006210,
    0o10000005416, 0o10000003216, 0o00300006410, 0o00100004062], [0, 1, 0, 2, 1, 2, 3, 1, 4]⟩,
   ⟨6, 0o431110030311100440311001140110011110400111130, 0, 1, 1, 3, [0o00300006210,
    0o00300006310, 0o00300006410, 0o00100004062], [0, 1, 2, 2, 3]⟩,
   ⟨6, 0o431110030311100440312001140110011110400112130, 0, 1, 1, 3, [0o00300006210,
    0o00300006410, 0o00100004062], [0, 1, 1, 1, 2]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0)])
    (imports :=
      [(4, 0o131000010110000410400001130), (4, 0o413000030110000110400004130)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1204
