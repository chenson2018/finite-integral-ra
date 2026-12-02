/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part81
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part83
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part91
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part96
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part99
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part101
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part102
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part104
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part106
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part112
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part114

/-!
# The refutation of $1162_{1316}$, part 116
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 116. -/
def lemmas116 : List CycleCode.ChunkLemma :=
  [⟨7, 0o344211040442210330312203340122022110220122220401122230, 0, 1, 4, 4, [0o00100021076,
    0o10200316704, 0o21100251670, 0o30400071034, 0o40100005271], [0, 1, 2, 1, 3, 3, 3, 4, 4]⟩,
   ⟨7, 0o442231030441230330122102310224021220430422230201413420, 0, 1, 2, 4, [0o50300007263,
    0o60506735042, 0o71100602374, 0o100001364507, 0o40000006327, 0o110500735024, 0o30100053071],
    [0, 1, 0, 2, 3, 4, 5, 4, 6]⟩,
   ⟨7, 0o242223020233420320221202420431024230410231430404221130, 0, 1, 2, 2, [0o50300007540,
    0o120300007540, 0o30000032167, 0o40100005074, 0o40300007621, 0o40000005047, 0o40100004075],
    [0, 1, 1, 2, 3, 3, 4, 2, 5, 4, 5, 0, 6, 6]⟩,
   ⟨7, 0o424114030232240220124303410213012220310123140203344120, 0, 1, 2, 2, [0o50300007542,
    0o120300007542, 0o00200023764, 0o40100004275, 0o130300047153, 0o40300007150], [0, 0, 1, 1, 2,
    0, 0, 3, 4, 4, 5, 5]⟩,
   ⟨7, 0o221314020231420220443101430132041310120134410203212220, 0, 1, 4, 2, [0o50300007465,
    0o30000035107, 0o120300007654, 0o40000005467, 0o141200501763, 0o150200364702, 0o160300107346],
    [0, 1, 2, 3, 4, 5, 5, 6, 4, 0, 1, 1]⟩,
   ⟨7, 0o242232020142430310224102320413022230140433110202414320, 0, 1, 2, 2, [0o50300007652,
    0o120300007652, 0o30000032067, 0o40000005267, 0o131300157064, 0o40100006572], [0, 1, 2, 0, 3,
    4, 5]⟩,
   ⟨7, 0o242232020142430310144102310413022330140433110202414320, 0, 1, 2, 2, [0o50300007652,
    0o120300007652, 0o30000032067, 0o40000005267, 0o171000415067], [0, 1, 2, 0, 3, 4]⟩]

/-- The networks of the lemmas of part 116 are well formed and occur in no representation. -/
theorem dead116 : ∀ p ∈ lemmas116.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas81.map (fun l => (l.n, l.code)),
       lemmas83.map (fun l => (l.n, l.code)),
       lemmas91.map (fun l => (l.n, l.code)),
       lemmas96.map (fun l => (l.n, l.code)),
       lemmas99.map (fun l => (l.n, l.code)),
       lemmas101.map (fun l => (l.n, l.code)),
       lemmas102.map (fun l => (l.n, l.code)),
       lemmas104.map (fun l => (l.n, l.code)),
       lemmas106.map (fun l => (l.n, l.code)),
       lemmas112.map (fun l => (l.n, l.code)),
       lemmas114.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 0), (4, 34), (9, 5), (12, 11), (2, 0), (1, 1), (5, 29), (8, 10), (3, 24), (10, 15),
       (0, 0), (9, 17), (6, 12), (7, 13), (7, 23), (11, 29)])
    (imports :=
      [(5, 0o221200020431000230410001430200021120),
       (6, 0o231240020134200410414001430310023140200323120),
       (6, 0o222120020233100220143002410410014330400214130),
       (5, 0o432200030422000430220002220400022230), (4, 0o222000020220000220400002230),
       (4, 0o122000010220000220200002220),
       (7, 0o324142040212210220341203140341012340140321310202121320),
       (6, 0o122430010342100240212002320210032120400412130),
       (7, 0o242223020213420320441402130314024340310231140204233120),
       (6, 0o212320020342100140314002340410042130200213120), (4, 0o222000020220000220200002220),
       (6, 0o422340030242100220212002320210042120300312140),
       (6, 0o232240020234200420213002420310023140100324110),
       (6, 0o131210010244300420114001310340023140200143320),
       (6, 0o224410020421300230134003210310031440200143120),
       (6, 0o311440040423200130422001230220034220100322210)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead81 <|
      CycleCode.dead_cons dead83 <|
      CycleCode.dead_cons dead91 <|
      CycleCode.dead_cons dead96 <|
      CycleCode.dead_cons dead99 <|
      CycleCode.dead_cons dead101 <|
      CycleCode.dead_cons dead102 <|
      CycleCode.dead_cons dead104 <|
      CycleCode.dead_cons dead106 <|
      CycleCode.dead_cons dead112 <|
      CycleCode.dead_cons dead114 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
