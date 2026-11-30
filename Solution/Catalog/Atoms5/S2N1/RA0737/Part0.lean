/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0737.Base

/-!
# The refutation of $737_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA737

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o433110030441100430221004320110011210300111140, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o433210030441100430221004320110021210300111140, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o343220040324100340431004230410023430100211110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o424320030324100240431003230410043430100211110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o141230010324100340431001230410023430100411110, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o224110020321100240431003230410011430200111120, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o322110040243100220431002330410014430200111120, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o422110030324100240431002230410013430200111120, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o224110020321100240431003230410011430400111130, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o322110040243100220431002330410014430400111130, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o422110030324100240431002230410013430400111130, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o344210040332100340221003420110022210300111140, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o334140040212400420114003110410012130200333120, 0, 1, 4, 3, [], []⟩]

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

end RACatalog.S2N1.RA737
