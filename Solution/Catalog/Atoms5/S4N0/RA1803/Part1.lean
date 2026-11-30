/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part0

/-!
# The refutation of $1803_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o423400040432000240320003330100042210, 0, 1, 4, 4, [0o00500543021], [0]⟩,
   ⟨5, 0o333300030424000340420003240200034220, 0, 1, 4, 4, [0o10500530214, 0o10500521304,
    0o20000103245, 0o30500532140], [0, 1, 2, 3]⟩,
   ⟨5, 0o234200020244000320420004440100024210, 0, 1, 4, 3, [0o40500542130], [0]⟩,
   ⟨5, 0o324400030244000220420004440100044210, 0, 1, 4, 3, [0o50200143502], [0]⟩,
   ⟨5, 0o224400020244000220420004440100044210, 0, 1, 4, 3, [0o51000043215], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 2), (0, 1), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(6, 0o344140030442300440243004420210012420300433130),
       (6, 0o241430020442300440223001420430042240300333330),
       (6, 0o224340020423400240432004240320033330100442210),
       (6, 0o224340020423400240432004240320033330300442230),
       (6, 0o443140040342200430422003440410012240400422140),
       (6, 0o443140040334200430342003330410014440200422120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
