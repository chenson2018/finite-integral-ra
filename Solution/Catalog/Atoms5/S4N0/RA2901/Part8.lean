/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2901.Base
public import Solution.Catalog.Atoms5.S4N0.RA2901.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2901.Part7

/-!
# The refutation of $2901_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2901

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨4, 0o231000020310000330100001110, 0, 1, 1, 4, [0o00300004320, 0o10100001342, 0o10100001243],
    [0, 1, 2]⟩,
   ⟨4, 0o321000030410000240100001110, 0, 1, 2, 4, [0o20100030142, 0o30100030142, 0o40100030142,
    0o50100002143, 0o60100020143, 0o70100002143], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (1, 1), (1, 3), (1, 5), (1, 2), (1, 4), (1, 6)])
    (imports :=
      [(4, 0o221000020210000220100001110), (5, 0o111100010343000130420001440200013220),
       (5, 0o121300010121000210440001240100031410), (5, 0o122300010121000210440002240100031410),
       (5, 0o123300010121000210440003240100031410), (5, 0o112100010433000140420002340100013210),
       (5, 0o143300010121000410420003240200031220), (5, 0o112100010433000140420002340300013230)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2901
