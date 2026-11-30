/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part0

/-!
# The refutation of $1688_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o224100020323000230210004220300013130, 0, 1, 2, 2, [], []⟩,
   ⟨5, 0o442200040222000420420002240200022220, 0, 1, 2, 3, [0o00100243051], [0]⟩,
   ⟨5, 0o424400040422000240220004220200042220, 0, 1, 2, 3, [0o10100432051], [0]⟩,
   ⟨5, 0o422200040222000220220002220300022230, 0, 1, 1, 2, [], []⟩,
   ⟨5, 0o213200020312000130210003120300022130, 0, 1, 2, 2, [0o20300215340], [0]⟩,
   ⟨5, 0o232400020232000320240002320100042410, 0, 1, 3, 3, [0o30000421035], [0]⟩,
   ⟨5, 0o313200030321000130210003220300021130, 0, 1, 2, 2, [], []⟩,
   ⟨5, 0o222300020321000230210002220300031130, 0, 1, 2, 2, [0o40300305241], [0]⟩,
   ⟨5, 0o322300030321000230210002220300031130, 0, 1, 2, 2, [], []⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(6, 0o422440040422200240222002220220042220300422230),
       (6, 0o424440040422200240222004220220042220300422230),
       (6, 0o243110020213300420422003140220013220200132220),
       (6, 0o324210030242100220133004410230022320100113310),
       (6, 0o143220010213300420422003140220023220200232220)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
