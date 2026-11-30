/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2903.Base

/-!
# The refutation of $2903_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2903

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o444410040434100440431004340410044340400111140, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o342410030434100440241002320210044420100111110, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o444410040434100440431004340410044340200111120, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o444410040434100440431004340410044340300111130, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o343310030221100420441003240310031430400111140, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o343310030221100420441003240310031430300111130, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o114220010214200120122004110220024220200222220, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o114430010312400130132004110420042340100342210, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o343410030222100420241003220210042420200111120, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o343410030222100420241003220210042420400111140, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o433310040421100340221003220210031220400111140, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o114440010212200120122004110430042240400422340, 0, 1, 2, 3, [], []⟩]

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

end RACatalog.S4N0.RA2903
