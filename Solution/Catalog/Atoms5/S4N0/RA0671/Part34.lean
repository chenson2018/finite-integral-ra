/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA0671.Base
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part33

/-!
# The refutation of $671_{3013}$, part 34
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA671

open Cslib.RelationAlgebra

/-- The lemmas of part 34. -/
def lemmas34 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010410000140100001110, 0, 1, 4, 2, [0o00300034210, 0o10300034210, 0o20100013042],
    [0, 1, 2]⟩,
   ⟨4, 0o121000010410000240100001110, 0, 1, 4, 2, [0o10100031042, 0o30300034210], [0, 1]⟩]

/-- The networks of the lemmas of part 34 are well formed and occur in no representation. -/
theorem dead34 : ∀ p ∈ lemmas34.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas33.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o111100010124000110410001240100014110), (5, 0o211100020124000110410001240100014110),
       (5, 0o112400010131000110410002340100041110), (5, 0o312100030124000110410002240100014110)])
    (CycleCode.dead_cons dead33 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA671
