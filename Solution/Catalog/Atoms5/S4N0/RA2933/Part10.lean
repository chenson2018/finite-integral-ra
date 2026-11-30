/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2933.Base
public import Solution.Catalog.Atoms5.S4N0.RA2933.Part9

/-!
# The refutation of $2933_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2933

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨4, 0o221000020410000240100001110, 0, 1, 3, 3, [0o00100030142, 0o10100002341, 0o20300024013,
    0o30100021043, 0o40400042130], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 2), (0, 4), (0, 1), (0, 3)])
    (imports :=
      [(5, 0o122200010131000210340002330200021420), (5, 0o113100010224000120320003230300014230),
       (5, 0o214200020334000130110004310200024120), (5, 0o414200040132000110310004330200022120),
       (5, 0o433300040421000340210003220100031110)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2933
