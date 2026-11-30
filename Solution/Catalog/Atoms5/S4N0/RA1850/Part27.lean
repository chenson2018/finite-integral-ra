/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part13
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part15
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part16
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part17
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part18
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part21
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part24
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part25
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part26

/-!
# The refutation of $1850_{3013}$, part 27
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 27. -/
def lemmas27 : List CycleCode.ChunkLemma :=
  [⟨5, 0o213100020432000140320003330100012210, 0, 1, 1, 2, [0o00400451320, 0o10300245031,
    0o20200214530, 0o30000104235, 0o40200241530, 0o50500510234, 0o60500542310, 0o70500542310,
    0o100400054031, 0o110000043215, 0o120000341025, 0o130300045021, 0o140400452310,
    0o150100021450, 0o160000102435, 0o170100403251], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 8, 14, 13, 15]⟩]

/-- The networks of the lemmas of part 27 are well formed and occur in no representation. -/
theorem dead27 : ∀ p ∈ lemmas27.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 0), (3, 4), (5, 2), (2, 11), (2, 12), (9, 1), (1, 9), (1, 10), (6, 0), (10, 0),
       (10, 1), (8, 1), (0, 59), (4, 0), (11, 0), (7, 1)])
    (imports :=
      [(6, 0o132110010221100320331002230420011340200111220),
       (6, 0o112430010212300120122002110210042220300332130),
       (6, 0o311420030323100130321001230210043220200211120),
       (6, 0o133320010122100310121003210410032240300211130),
       (6, 0o131420010322100330231001220310042330200211120),
       (6, 0o211330020133300110221001320410033240200331120),
       (6, 0o121210010123100210432001240320023330100112210),
       (6, 0o221210020123100210432001240320023330100112210),
       (5, 0o311200030123000110210001220300023130),
       (6, 0o122110010213100220432002140320013330200112220),
       (6, 0o232420020311200330132002110210041320200222120),
       (5, 0o311300030122000110210001220300032130),
       (6, 0o112310010312100130432002140320032330100112210),
       (5, 0o313200030321000130210003220100021110),
       (6, 0o133320010212100320143003110210032420300213130),
       (6, 0o121330010221100220433001240330031330200313320)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
