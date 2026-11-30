/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2853.Base
public import Solution.Catalog.Atoms5.S4N0.RA2853.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2853.Part10

/-!
# The refutation of $2853_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2853

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨4, 0o243000020330000430200003320, 0, 1, 1, 3, [0o00400041032], [0]⟩,
   ⟨4, 0o211000020430000140400001340, 0, 1, 3, 2, [0o10100032041, 0o20400041023, 0o30400040321],
    [0, 1, 2]⟩,
   ⟨4, 0o211000020330000130200001320, 0, 1, 1, 3, [0o40300024013], [0]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 1), (1, 2), (1, 7)])
    (imports :=
      [(5, 0o312200030243000120330002430200023320), (5, 0o212100020314000130340002130200014420),
       (5, 0o231300020441000340310001430200031120), (5, 0o341200030134000410210001320400024140),
       (5, 0o233200020132000310210003320100022110)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2853
