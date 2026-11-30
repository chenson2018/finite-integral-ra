/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0583.Base
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part13
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part16

/-!
# The refutation of $583_{1316}$, part 17
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA583

open Cslib.RelationAlgebra

/-- The lemmas of part 17. -/
def lemmas17 : List CycleCode.ChunkLemma :=
  [⟨5, 0o112100010121000110210002220400011130, 0, 1, 3, 4, [0o00100043251, 0o10300435102,
    0o10300345102, 0o20100041352, 0o10300245103, 0o20100041253, 0o20100031254, 0o30100431250], [0,
    1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨5, 0o424200030121000210210003220200021120, 0, 1, 1, 3, [0o40000213045, 0o10100324150], [0,
    1]⟩,
   ⟨5, 0o221100020323000240420001230100014210, 0, 1, 2, 2, [0o50300005240, 0o60300425130,
    0o50300005341, 0o61300435021, 0o70300005123], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o421100030323000240420001230100014210, 0, 1, 2, 2, [0o50300005240, 0o100200412530,
    0o110500514032, 0o120200403521, 0o130300215034, 0o70300005123], [0, 1, 2, 3, 4, 5, 5]⟩]

/-- The networks of the lemmas of part 17 are well formed and occur in no representation. -/
theorem dead17 : ∀ p ∈ lemmas17.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (3, 0), (3, 1), (3, 2), (3, 3), (2, 0), (3, 4), (0, 0), (3, 6), (3, 7), (3, 5),
       (3, 8)])
    (imports :=
      [(5, 0o112200010122000110220002220400022230),
       (6, 0o132110010221100420442002230420011330100112210),
       (6, 0o131310010213100420232001120310044440200112120),
       (6, 0o121310010213100220234001120310044440400113130),
       (6, 0o211210020223400120131001210210024420300131140), (4, 0o122000010220000220100002210),
       (6, 0o231210020144200410242001320210023320300122140), (4, 0o234000020320000440400003230),
       (6, 0o123410010322100240142004210420032330300112240),
       (6, 0o232410020112300410142002110420032330300142240),
       (6, 0o142210010422100330132002210320022440400112230),
       (6, 0o442420030212100320213002120410032130300214140)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA583
