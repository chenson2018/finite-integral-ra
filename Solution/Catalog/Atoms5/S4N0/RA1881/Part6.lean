/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1881.Base
public import Solution.Catalog.Atoms5.S4N0.RA1881.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1881.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1881.Part5

/-!
# The refutation of $1881_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1881

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o412200040241000120440002440300021430, 0, 1, 1, 3, [0o00400250314, 0o10000024315,
    0o20300025314, 0o30300045132, 0o40000102345], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o143200010344000430410003440200024120, 0, 1, 1, 2, [0o50400350214, 0o60300045132,
    0o70000103245, 0o100300035214, 0o110000034215], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o434200040124000310420004240400024240, 0, 1, 3, 3, [0o120500524013, 0o130500524013,
    0o140400453102, 0o150400453102, 0o160400354120, 0o170100140253], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o324100030244000220440004440300014430, 0, 1, 4, 3, [0o200300415032, 0o211100004051], [0,
    1]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 2), (2, 0), (2, 4), (2, 1), (2, 3), (2, 6), (2, 5), (2, 7), (0, 2), (2, 8), (2, 9),
       (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (1, 0)])
    (imports :=
      [(6, 0o142410010133300410132002310440043340200132420),
       (6, 0o421310040124100210422001240440034240300112430),
       (6, 0o411320040124100110433001240440034340200213420),
       (6, 0o213140020124100110333003230440014340200413420),
       (6, 0o344230030412100440213004120430022140300313330),
       (6, 0o143410010122200410122003210440042240300122430),
       (6, 0o212410020131400110222002320440041240300142430),
       (6, 0o244320020412100440312004130420032140200212220),
       (6, 0o411220040134100110422001340440024240300212430),
       (6, 0o421210040134100210433001340440024340200113420),
       (6, 0o113330010324100130244003220440034440200314420),
       (6, 0o133330010324100330244003220440034440200314420),
       (6, 0o144230010133300410241004320440023440200331420),
       (6, 0o344230030133300410241004320440023440200331420),
       (6, 0o342140030133300410432002340440013340200432420),
       (6, 0o444320040233400420234004320310033330300244130),
       (6, 0o411320040334400130433001340440034340200243420), (4, 0o124000010420000240200004220)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1881
