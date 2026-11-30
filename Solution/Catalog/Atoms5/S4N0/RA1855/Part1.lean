/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1855.Base
public import Solution.Catalog.Atoms5.S4N0.RA1855.Part0

/-!
# The refutation of $1855_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1855

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o224400020312000230210004120400042140, 0, 1, 1, 4, [0o00300425013, 0o10300425013,
    0o20300425013, 0o30300145230, 0o40300145230], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o212300020142000110420002440100032210, 0, 1, 4, 3, [], []⟩,
   ⟨5, 0o432100040342000330120002410400012240, 0, 1, 4, 1, [0o50300325104], [0]⟩,
   ⟨5, 0o431200040321000330210001220400021140, 0, 1, 1, 4, [0o60300325014], [0]⟩,
   ⟨5, 0o441400040231000420210001320400041140, 0, 1, 1, 4, [0o70300325041], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 11), (0, 16), (0, 20)])
    (imports :=
      [(6, 0o224420020212300220142004110420042440100232210),
       (6, 0o234420020212300320142004110420042440100232210),
       (6, 0o244420020212300420142004110420042440100232210),
       (6, 0o442140040222400420231002220310012330200441120),
       (6, 0o442140040322400430231002220310012330200441120),
       (6, 0o324240030212300220142004110420022440100432210),
       (6, 0o321240030212300220142001110420022440100432210),
       (6, 0o231430020214200320144001110440044440100324410)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1855
