/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0706.Base

/-!
# The refutation of $706_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA706

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o242320020443100330232002320310044440200212120, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o141220010324300340433001230430023430300244440, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o333320040443100430232004320310044440200212120, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o333410040333200440242004420410034330100122110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o333320040423200430341004240310044340100221110, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o433320030334200440242004420410043330100222110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o141210010324400340434001230440023430400133330, 0, 1, 3, 2, [], []⟩,
   ⟨6, 0o223340020323400240231004220310044440100331110, 0, 1, 3, 2, [], []⟩,
   ⟨6, 0o224310020443200230232003320310044440100122110, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o434310030323200440441003230310044340200121120, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o224110020321100240213003220410011130400114130, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o224330020423300230231003220310044440200441120, 0, 1, 4, 1, [], []⟩]

/-- The networks of the lemmas of part 0 are well formed and occur in no representation. -/
theorem dead0 : ∀ p ∈ lemmas0.map (fun l => (l.n, l.code)), code.Good p :=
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

end RACatalog.S2N1.RA706
