/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1206.Base
public import Solution.Catalog.Atoms5.S2N1.RA1206.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1206.Part3

/-!
# The refutation of $1206_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1206

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o141100010131000310110001410100011110, 0, 1, 4, 1, [0o00400051342, 0o10000004205,
    0o20300425013, 0o30300425013], [0, 1, 2, 3]⟩,
   ⟨5, 0o341100040431000330110001410100011110, 0, 1, 4, 1, [0o20000423105, 0o30000423105], [0,
    1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1), (1, 2)])
    (imports :=
      [(6, 0o411110030111100110411001130110011110400111130), (4, 0o413000030110000110400004130),
       (6, 0o431110030311100440311001140110011110400111130),
       (6, 0o431110030311100440312001140110011110400112130)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1206
