/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part9
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part12
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part13

/-!
# The refutation of $1850_{3013}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211100020412000140320001130300012230, 0, 1, 4, 3, [0o00500530214, 0o10500532014,
    0o20500530214, 0o30500532014, 0o40500532014, 0o50300205431, 0o60400050321, 0o70400052341,
    0o100500532014, 0o110300105324, 0o120500532014, 0o130300405231, 0o140300205431,
    0o150300015320], [0, 1, 2, 3, 4, 5, 6, 7, 6, 8, 9, 10, 11, 12, 13, 13, 13]⟩,
   ⟨5, 0o133200010422000340210003220100022110, 0, 1, 4, 3, [0o160500512304, 0o170100342051,
    0o200500532140, 0o210100432051, 0o220500512304, 0o230100234051], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 24), (3, 7), (0, 25), (1, 16), (1, 18), (1, 19), (6, 0), (4, 0), (1, 5), (7, 6),
       (1, 17), (5, 2), (1, 20), (2, 0), (0, 44), (7, 7), (0, 45), (7, 8), (3, 8), (7, 9)])
    (imports :=
      [(6, 0o241320020241200420231001420310031330100221110),
       (6, 0o214330020421200140231004220310031330100321110),
       (6, 0o441320040241200420231001420310031330100221110),
       (6, 0o124320010421200240231004220310031330100221110),
       (6, 0o124330010421200240231004220310031330100321110),
       (6, 0o221430020412300240413001140210042120100333110),
       (5, 0o422300040223000220410002240300033130), (5, 0o223300020413000240210003120100033110),
       (6, 0o424320040421200240231004220310031330100221110),
       (6, 0o331310030422100340424001240420032240100114210),
       (6, 0o144320010421200440231004220310031330100221110),
       (6, 0o131210010422300340413001240430022140100133310),
       (6, 0o241430020412300440413001140210042120100333110),
       (5, 0o313300030244000120420003440200034220),
       (6, 0o321410030221300220413001240210041120200133120),
       (6, 0o142120010322300430122002210410012240300232130),
       (6, 0o223140020421200240231003220310011330200421120),
       (6, 0o132230010422200340122002210410022240300322130),
       (6, 0o331410030221300320413001240210041120200133120),
       (6, 0o431320040121200310223001220410031240300223130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
