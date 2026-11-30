/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2933.Base
public import Solution.Catalog.Atoms5.S4N0.RA2933.Part6
public import Solution.Catalog.Atoms5.S4N0.RA2933.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2933.Part8

/-!
# The refutation of $2933_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2933

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o122200010131000210340002330200021420, 0, 1, 4, 1, [0o00200132504, 0o10300405213,
    0o20300125304, 0o30100432150, 0o40300125304, 0o50200002503, 0o60000001205], [0, 1, 2, 3, 4, 5,
    5, 5, 6, 6, 6, 6, 6, 6, 6, 6]⟩,
   ⟨5, 0o414200040132000110310004330200022120, 0, 1, 4, 3, [0o70100031254, 0o100000003105,
    0o110300035124, 0o120100023154], [0, 1, 1, 2, 3]⟩,
   ⟨5, 0o113100010224000120320003230300014230, 0, 1, 4, 4, [0o130300025413, 0o140300005140,
    0o150200413502, 0o50200003504, 0o160100301452, 0o170100301452], [0, 1, 2, 3, 4, 1, 5, 3]⟩,
   ⟨5, 0o433300040421000340210003220100031110, 0, 1, 1, 4, [0o70500524013], [0]⟩,
   ⟨5, 0o214200020334000130110004310200024120, 0, 1, 4, 1, [0o200300235140, 0o100300005341,
    0o210300135240, 0o60100002350, 0o60000001305], [0, 1, 2, 3, 3, 3, 4, 4, 4]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (1, 0), (1, 1), (2, 5), (1, 4), (0, 28), (2, 6),
       (2, 7), (1, 3), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)])
    (imports :=
      [(6, 0o331220030121100310342001230410021440200212120),
       (6, 0o222210020442100240312002430310022130300112130),
       (6, 0o313220030314200130243003120110024410200223120),
       (6, 0o122220010133100210334002330120023310400214240),
       (6, 0o313220030314200130343003130110024410200223120), (4, 0o341000030440000440100001410),
       (4, 0o321000030440000240400001440), (6, 0o221420020312400230334001130110042310200244120),
       (4, 0o321000030230000220400001340), (5, 0o231400020321000330340001230100041410),
       (6, 0o122420010132100210324002330340042230200214420),
       (6, 0o241340020113200410241001120310033430200421120), (4, 0o444000040330000430100004310),
       (6, 0o312110030243300120342002430410013440200132120),
       (6, 0o421120040314200230343001130210014420200223120),
       (6, 0o421320040314200230343001130210034420200223120),
       (6, 0o321110030332400230114001310420012140200144220),
       (6, 0o311420030332400130234001320110042310200244120)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2933
