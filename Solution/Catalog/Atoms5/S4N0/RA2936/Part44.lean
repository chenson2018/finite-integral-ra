/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2936.Base
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part40
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part43

/-!
# The refutation of $2936_{3013}$, part 44
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2936

open Cslib.RelationAlgebra

/-- The lemmas of part 44. -/
def lemmas44 : List CycleCode.ChunkLemma :=
  [⟨4, 0o323000030320000230100003210, 0, 1, 3, 3, [0o00100032041, 0o10100003142, 0o00100023140,
    0o20400042130, 0o30100003142, 0o10100012043, 0o30100012043, 0o40300004320], [0, 1, 2, 3, 4, 5,
    6, 7]⟩,
   ⟨4, 0o332000030310000330300002130, 0, 1, 3, 2, [0o50000010234, 0o60000023014, 0o30000023014,
    0o70200010432, 0o10200031420, 0o100200031420, 0o40100003241, 0o110200030421, 0o120100031240,
    0o130100003241], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩]

/-- The networks of the lemmas of part 44 are well formed and occur in no representation. -/
theorem dead44 : ∀ p ∈ lemmas44.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas40.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (0, 0), (1, 4), (1, 5), (1, 7), (1, 8), (1, 6), (1, 9),
       (1, 10)])
    (imports :=
      [(5, 0o332200030213000320310002130300023130), (5, 0o313200030233000120330003330100023310),
       (5, 0o232300020332000330210002320300032130), (5, 0o313200030233000120330003330200023320),
       (4, 0o333000030330000330200003320), (5, 0o333200030123000310320003230100023210),
       (5, 0o313200030232000120330003330200022320), (5, 0o323300030321000230420003240300031230),
       (5, 0o323200030233000220330003330100023310), (5, 0o213300020313000130420003140300033230),
       (5, 0o332200030323000330410002240300023130), (5, 0o213300020343000130430003440200033320)])
    (CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2936
