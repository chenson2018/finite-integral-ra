/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base

/-!
# The refutation of $1173_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o134300010231000420230003420400041430, 0, 1, 2, 2, [], []⟩,
   ⟨5, 0o134300010343000440230003320400044430, 0, 1, 2, 2, [], []⟩,
   ⟨7, 0o221321020312440240113101110343042140230234320401314430, 0, 1, 2, 2, [], []⟩,
   ⟨7, 0o232443020432310430243102420211032320110344110304111140, 0, 1, 1, 2, [], []⟩,
   ⟨7, 0o242433020342140340231402320211032420110411110304331140, 0, 1, 2, 1, [], []⟩,
   ⟨7, 0o212343020442140130421302330211042220110311110304341140, 0, 1, 2, 1, [], []⟩,
   ⟨7, 0o122334010442310230424102330211042220110443110403111130, 0, 1, 1, 2, [], []⟩,
   ⟨7, 0o243231020323430340243104220211024320110434110301411140, 0, 1, 1, 2, [], []⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
