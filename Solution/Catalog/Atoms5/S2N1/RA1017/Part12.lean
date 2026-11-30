/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1017.Base
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part11

/-!
# The refutation of $1017_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1017

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨5, 0o232200020422000430110002210200022120, 0, 1, 3, 3, [0o00300315240, 0o10300435210,
    0o11300345201, 0o20300435210, 0o30100431052, 0o41400054012, 0o50100431052, 0o51100340152,
    0o60100431052, 0o40400053102], [0, 1, 2, 3, 4, 5, 6, 7, 5, 8, 9, 5, 9]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (0, 0), (1, 4), (1, 5)])
    (imports :=
      [(6, 0o214220020412200130114003110410022130200223120),
       (6, 0o243220020142200310134004310110022410200223120),
       (6, 0o243220020342200340134004310110022410200223120),
       (6, 0o222130020221400220241002220310011340200431120),
       (5, 0o334200040224000420210003220100023110),
       (6, 0o222430020221400220241002220310031340200431120),
       (6, 0o222430020223400220241002220310034340200431120)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1017
