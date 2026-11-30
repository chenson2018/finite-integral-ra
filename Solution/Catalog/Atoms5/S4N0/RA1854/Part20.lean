/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part11
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part12
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part15
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part16
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part17
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part18
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part19

/-!
# The refutation of $1854_{3013}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨5, 0o214300020142000110410004440400032140, 0, 1, 4, 4, [0o00500504312, 0o10500504312,
    0o20500540312, 0o30500504312, 0o40300035214, 0o50300015403, 0o60500504312, 0o70100034051,
    0o100500504312, 0o110400050432, 0o120500540312, 0o130300025043, 0o140500504312,
    0o150500504312, 0o160500503214], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 5, 13, 7, 14, 5,
    7]⟩,
   ⟨5, 0o324400030244000220440004440100044410, 0, 1, 1, 3, [0o170200042531], [0]⟩,
   ⟨5, 0o211100020341000130320001430200011220, 0, 1, 3, 3, [0o200100321054, 0o210100321054,
    0o220100321054, 0o230100321054, 0o240100321054, 0o250100321054, 0o260500531204,
    0o270100321054, 0o300100321054, 0o310100321054, 0o320100321054, 0o330100321054,
    0o340100321054, 0o350100321054, 0o360100321054], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 2), (4, 3), (0, 9), (3, 2), (8, 1), (1, 0), (4, 4), (2, 0), (4, 5), (7, 0), (6, 3),
       (5, 0), (6, 4), (4, 6), (8, 2), (8, 3), (6, 18), (6, 21), (6, 23), (8, 23), (8, 25),
       (8, 28), (6, 19), (8, 26), (6, 20), (6, 22), (6, 24), (6, 25), (8, 24), (8, 27), (8, 29)])
    (imports :=
      [(6, 0o411420040324100130241001220410044440400211140),
       (6, 0o431420040324100330241001220410044440400211140),
       (6, 0o441420040324100430241001220410044440400211140),
       (6, 0o412420040324100130241002220410044440400211140),
       (6, 0o241430020214200420243001120410044440400323140),
       (5, 0o444400040442000440320004430200042220),
       (6, 0o414420040324100130241004220410044440400211140),
       (5, 0o224400020344000230440004440400044440),
       (6, 0o411430040324100130241001220410044440400311140),
       (5, 0o431300040321000330210001220100031110),
       (6, 0o441430040324100430241001220410044440400311140),
       (5, 0o311100030412000140320001130200012220),
       (6, 0o432430040324100330241002220410044440400311140),
       (6, 0o414430040324100130241004220410044440400311140),
       (6, 0o424430040214300220142004110410044440400332140),
       (6, 0o441410040243400420424001440430043240400144340),
       (6, 0o341120030321100430231001220310011330100211110),
       (6, 0o341120030321100430231001220310011330200211120),
       (6, 0o341120030321100430231001220310011330300211130),
       (6, 0o341320030321100430231001220310031330100211110),
       (6, 0o341320030321100430231001220310031330200211120),
       (6, 0o341320030321100430231001220310031330300211130),
       (6, 0o431310040431200340321001330210031220100121110),
       (6, 0o341420030321100430231001220310041330200211120),
       (6, 0o341120030322100430231001220310012330100211110),
       (6, 0o341120030322100430231001220310012330200211120),
       (6, 0o341120030322100430231001220310012330300211130),
       (6, 0o341120030322100430231001220310012330400211140),
       (6, 0o341320030322100430231001220310032330100211110),
       (6, 0o341320030322100430231001220310032330200211120),
       (6, 0o341320030322100430231001220310032330300211130)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
