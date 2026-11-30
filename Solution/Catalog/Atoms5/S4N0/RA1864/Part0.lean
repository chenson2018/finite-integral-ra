/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1864.Base

/-!
# The refutation of $1864_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1864

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o341110030312100430231001120310012330100111110, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o121310010411100240321001130210031220100111110, 0, 1, 3, 2, [], []⟩,
   ⟨6, 0o331420030324100330111001210110044110100211110, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o441210040311100430142001110310021430100112110, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o112110010413100140341002130410013440100111110, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o112430010413200140111002110110043110100321110, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o314120030412100140113004110310012130400213140, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o314320030432100140111004310110032110100211110, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o223410020432100240111003310110042110100111110, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o114130010413100140112004110210013120400312140, 0, 1, 2, 2, [], []⟩]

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

end RACatalog.S4N0.RA1864
