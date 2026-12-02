/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA0671.Base
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part34

/-!
# The refutation of $671_{3013}$, part 35
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA671

open Cslib.RelationAlgebra

/-- The lemmas of part 35. -/
def lemmas35 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 4, [0o00200002310, 0o10100002130, 0o11100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 35 are well formed and occur in no representation. -/
theorem dead35 : ∀ p ∈ lemmas35.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas34.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o111000010410000140100001110), (4, 0o121000010410000240100001110)])
    (CycleCode.dead_cons dead34 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA671
