/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0338.Base
public import Solution.Catalog.Atoms5.S2N1.RA0338.Part0

/-!
# The refutation of $338_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA338

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o112200010221000120110002210200021120, 0, 1, 4, 4, [0o00500504231], [0]⟩,
   ⟨5, 0o211100020211000120110001110400011130, 0, 1, 2, 3, [0o10500503412], [0]⟩,
   ⟨5, 0o314400040141000110410003330300031140, 0, 1, 3, 2, [0o20000430215, 0o30000430215], [0,
    1]⟩,
   ⟨5, 0o343300040211000320110004110400041130, 0, 1, 2, 3, [0o40500543210], [0]⟩,
   ⟨5, 0o312400040121000110210002220200031120, 0, 1, 3, 4, [0o50100430251, 0o60100430251], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 3), (0, 4), (0, 5), (0, 7), (0, 8)])
    (imports :=
      [(6, 0o341340040211200320112001110210041120200322120),
       (6, 0o211310020113100110212001120110044110100112110),
       (6, 0o341430040114400310143001110440033330200434320),
       (6, 0o341440040114400310143001110440033330200334320),
       (6, 0o344320040343300340211003320110044110400241130),
       (6, 0o341320040114200310132001110420043430400222230),
       (6, 0o341420040114200310132001110420033430400222230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA338
