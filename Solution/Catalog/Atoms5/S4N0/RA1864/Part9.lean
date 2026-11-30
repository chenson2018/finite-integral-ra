/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1864.Base
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part7
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part8

/-!
# The refutation of $1864_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1864

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o221100020334000230410001340100014110, 0, 1, 3, 1, [0o00100004150, 0o10000124035,
    0o20100013452, 0o30000102435], [0, 1, 0, 2, 3]⟩,
   ⟨5, 0o112200010134000110430002340300024330, 0, 1, 1, 1, [0o40300005432, 0o00100003254,
    0o01100003254, 0o02100004253, 0o50000214305, 0o60000204315, 0o02100004352, 0o50000304215,
    0o60000314205], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 0), (2, 1), (2, 2), (0, 0), (2, 3), (2, 4)])
    (imports :=
      [(4, 0o111000010110000110300001130), (6, 0o411310040213100120124001110430033240100114310),
       (6, 0o141310010311400430243001120420031440100143210),
       (6, 0o141310010114300410232001120240034320100132410), (4, 0o111000010110000110100001110),
       (6, 0o411310040233100120123001310420033240100113210),
       (6, 0o311410030243100120124001410320043230100114210)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1864
