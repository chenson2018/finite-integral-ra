/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1311.Base

/-!
# The refutation of $1311_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1311

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o112330010213400120133002110420044430100434210, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o112230010213400120134002110410024430200433120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o112340010213400120123002110410044230200334120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o112430010212400120143002110320032340200434220, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o122230010223400220134002210410024430200433120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o122340010223400220123002210410044230200334120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o122340010222400220142002210410042330200332120, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o112430010211300120113002110310031140100444110, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o112430010211300120113002110310031140200444120, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o112430010214300120123002110310033240100444110, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o112410010211300120113002110410031130100144110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o112410010211300120113002110410031130200144120, 0, 1, 4, 4, [], []⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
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

end RACatalog.S2N1.RA1311
