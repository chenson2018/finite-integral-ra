/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part9
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part13
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part14
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part16
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part20
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part21

/-!
# The refutation of $1850_{3013}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨5, 0o212300020143000110430002440100033310, 0, 1, 1, 2, [0o00400051304, 0o10300305214,
    0o20100043150, 0o30000431205, 0o40000431205, 0o50500531204, 0o60000421305, 0o70000421305,
    0o101500512430, 0o110500531204, 0o120300315204, 0o130300025304, 0o140400153402,
    0o130300025403, 0o150400153402, 0o160200412530, 0o170200412530, 0o200200412530,
    0o210100403251, 0o220400352140], [0, 1, 2, 3, 4, 5, 0, 6, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19]⟩,
   ⟨5, 0o311300030122000110210001220300032130, 0, 1, 4, 3, [0o01200040521, 0o230400150342,
    0o241300105432, 0o250100103254, 0o21200010523, 0o261100031254, 0o270300215043], [0, 1, 2, 0,
    3, 4, 4, 4, 5, 6]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 0), (5, 1), (4, 0), (3, 5), (3, 6), (3, 7), (3, 8), (1, 7), (3, 3), (3, 10), (3, 11),
       (9, 0), (3, 9), (3, 12), (3, 13), (0, 22), (3, 14), (10, 0), (3, 15), (2, 35), (2, 10),
       (10, 2), (8, 0), (6, 23)])
    (imports :=
      [(5, 0o211100020412000140320001130300012230),
       (6, 0o311420030131300110122001310410041240200232120),
       (5, 0o223300020413000240210003120100033110),
       (6, 0o221310020413200240412001140310033130100122110),
       (6, 0o221320020413200240412001140310033130100222110),
       (6, 0o221130020413200240412001140310013130300322130),
       (6, 0o122320010413200240412002140310033130100222110),
       (6, 0o122340010413200240412002140310033130100422110),
       (6, 0o331310030434100340112001310320034130200112220),
       (6, 0o222120020413200240412002140310013130300222130),
       (6, 0o421320040241200220213001420310031130300223130),
       (5, 0o213100020214000120320003130300014230),
       (6, 0o242140020411200440231002120310011330300421130),
       (6, 0o242140020441200440231002420310011330300421130),
       (6, 0o212230020424100140413002240210024120300313130),
       (6, 0o213230020424100140413003240210024120300313130),
       (6, 0o214230020424100140413004240210024120300313130),
       (6, 0o321220030331100230144001310440021440200214420),
       (6, 0o414230040424100140413004240210024120300313130),
       (6, 0o332120030413200340231002120310013330100221110),
       (6, 0o221330020423100240413001240210033120100313110),
       (6, 0o322310030214300220123002110210034220300133130),
       (5, 0o313200030321000130210003220100021110),
       (6, 0o231110020331200330432001340320011330300122230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
