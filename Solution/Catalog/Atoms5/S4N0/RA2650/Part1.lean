/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2650.Base
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part0

/-!
# The refutation of $2650_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o113400010141000110310003430200041120, 0, 1, 4, 4, [0o00500503214, 0o10100140352], [0,
    1]⟩,
   ⟨5, 0o334400030141000310110004410200041120, 0, 1, 4, 3, [0o20100431250], [0]⟩,
   ⟨5, 0o433300040421000340110003210100031110, 0, 1, 3, 4, [0o30100341052, 0o40500514230], [0,
    1]⟩,
   ⟨5, 0o331300030141000310310001430200031120, 0, 1, 4, 4, [0o50400154203], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(6, 0o421440040112400210141001110310042430300441130),
       (6, 0o324430030414100240141004110310044430200311120),
       (6, 0o343440030411100440132003110210041320400412140),
       (6, 0o421340040331300230141001310310031430200431120),
       (6, 0o423430040312100230343003130410042440100313110),
       (6, 0o413240040124300110333003230110024310100433110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2650
