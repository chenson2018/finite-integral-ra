/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2955.Base
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part7

/-!
# The refutation of $2955_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o224310020423100240321004230210033220100111110, 0, 1, 1, 4, [0o00300006340,
    0o00300006250], [0, 1]⟩,
   ⟨6, 0o234110020431100340231004320310011330200111120, 0, 1, 1, 4, [0o00300006430,
    0o00300006520], [0, 1]⟩,
   ⟨6, 0o234210020431100340231004320310021330200111120, 0, 1, 1, 4, [0o00300006430,
    0o00300006520], [0, 1]⟩,
   ⟨6, 0o234110020431100340231004320310011330300111130, 0, 1, 1, 4, [0o00300006430,
    0o00300006520], [0, 1]⟩,
   ⟨6, 0o234210020431100340231004320310021330300111130, 0, 1, 1, 4, [0o00300006430,
    0o00300006520], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(4, 0o341000030410000440100001110)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
