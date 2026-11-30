/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1801.Base
public import Solution.Catalog.Atoms5.S4N0.RA1801.Part6

/-!
# The refutation of $1801_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1801

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o431200040121000310210001220200021120, 0, 1, 1, 3, [0o00400254310, 0o10400354012,
    0o20400354210], [0, 1, 2]⟩,
   ⟨5, 0o231200020131000310210001320200021120, 0, 1, 1, 4, [0o00200321540, 0o30400251340,
    0o40400354012], [0, 1, 2]⟩,
   ⟨5, 0o321200030131000210410001340300021130, 0, 1, 1, 2, [0o10200231540, 0o32200021543,
    0o50400351042], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 6)])
    (imports :=
      [(6, 0o131210010213100320412001140210023120200112120),
       (6, 0o141210010313100430213001120210023120200113120),
       (6, 0o141210010413100440312001130210023120200112120),
       (6, 0o121310010413100240312001130210033120200112120),
       (6, 0o121310010414100240213001120210034120200113120),
       (6, 0o131310010214100320314001130210034120200114120)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1801
