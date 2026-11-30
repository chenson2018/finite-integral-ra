/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1855.Base
public import Solution.Catalog.Atoms5.S4N0.RA1855.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1855.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1855.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1855.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1855.Part7

/-!
# The refutation of $1855_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1855

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222100020442000240240002420100012410, 0, 1, 2, 3, [0o00300005120, 0o10100012354,
    0o20200432510, 0o30100231450, 0o40200342510, 0o50200432510], [0, 0, 0, 0, 0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o234400020221000320410004240200041120, 0, 1, 1, 3, [0o60400354120, 0o70400354120,
    0o100400354120], [0, 1, 2]⟩,
   ⟨5, 0o214100020442000140420004440200012220, 0, 1, 3, 1, [0o00200000541, 0o110000342015,
    0o120100342051, 0o130100041253], [0, 1, 2, 0, 3]⟩,
   ⟨5, 0o224300020142000210420004440100032210, 0, 1, 4, 3, [0o140300025410, 0o150300435210], [0,
    1]⟩,
   ⟨5, 0o134200010242000320130004410400022340, 0, 1, 4, 1, [0o160200134502, 0o170200201543], [0,
    1]⟩,
   ⟨5, 0o224300020143000210430004440100033310, 0, 1, 4, 2, [0o201100003254, 0o210300435210], [0,
    1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (4, 0), (4, 2), (0, 0), (4, 1), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 9),
       (4, 8), (1, 1), (4, 10), (4, 11), (4, 12), (2, 1), (4, 13)])
    (imports :=
      [(4, 0o312000030210000120400002140), (6, 0o142210010243200420422002440120023210100122210),
       (6, 0o222210020414200240224002120320024230100124210),
       (6, 0o422240040421200240231002220310021330200421120),
       (6, 0o244420020212100420224004120320042230100214210),
       (6, 0o222210020444200240224002420320024230100124210),
       (6, 0o222210020333100230434002340420023340100114210),
       (6, 0o222210020433100240434002340420023340100114210),
       (6, 0o322210030333100230434002340420023340100114210),
       (6, 0o242420020114300410242002120230044420100232310),
       (6, 0o242240020114400410224002120320024230100444210),
       (6, 0o122320010413200240414002140340033130300224430),
       (5, 0o424200040134000210430004340100024310),
       (6, 0o242430020414200440434002140420044340100324210),
       (6, 0o441410040122200410223001220430042240300123330),
       (6, 0o313320030442200140144003410420032440100224210),
       (5, 0o224200020143000210430004440100023310),
       (6, 0o242430020414300440424002140430044240100334310)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1855
