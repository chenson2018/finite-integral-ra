/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part21

/-!
# The refutation of $2627_{3013}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨5, 0o113100010221000120210003220400011140, 0, 1, 4, 2, [0o00400051324, 0o10300325014], [0,
    1]⟩,
   ⟨5, 0o114100010221000120210004220400011140, 0, 1, 4, 2, [0o10100321054, 0o21300005140], [0,
    1]⟩,
   ⟨5, 0o221100020234000220310001330100014110, 0, 1, 4, 4, [0o30300245031, 0o41100001054,
    0o50300005301], [0, 1, 2]⟩,
   ⟨5, 0o314100030221000120210004220400011140, 0, 1, 4, 2, [0o30100321054, 0o21300005140], [0,
    1]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (1, 0), (2, 2), (0, 3), (0, 5)])
    (imports :=
      [(6, 0o441110040222300420223001220210012220100133110),
       (6, 0o221210020212100220424001140410022240300114130), (4, 0o244000020440000440300004430),
       (6, 0o221230020212100220424001140410022240300314130), (4, 0o343000030430000440100003310),
       (4, 0o144000010430000440100004310)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
