/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part39
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part47
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part49
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part52
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part60
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part63
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part67
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part71

/-!
# The refutation of $1173_{1316}$, part 73
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 73. -/
def lemmas73 : List CycleCode.ChunkLemma :=
  [⟨6, 0o442130030312400340431002130310012440300431140, 0, 1, 1, 2, [0o00300006054,
    0o10400160245, 0o20400263054, 0o31000403256], [0, 1, 0, 2, 3, 1, 0]⟩,
   ⟨6, 0o134330010213100420343003140440044330400414330, 0, 1, 2, 4, [0o40100210465,
    0o51000134526, 0o00300006215, 0o60300046512, 0o71200024615, 0o100200520613, 0o110400162054,
    0o120400165432, 0o130400162054, 0o141400062514, 0o00100005461, 0o151400365024, 0o00300006523,
    0o160500630524], [0, 1, 2, 3, 4, 2, 5, 2, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
   ⟨6, 0o334140040131400410131003410230011420400331430, 0, 1, 2, 2, [0o171400064253,
    0o200400564023, 0o210000024536, 0o00300006452, 0o221500604253, 0o231400564023], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨6, 0o443330030321400340241004220310041340300431140, 0, 1, 1, 2, [0o240000410536,
    0o251200401653, 0o141200053640, 0o261200401653, 0o270200530614, 0o300000150436,
    0o311200401653], [0, 1, 2, 3, 4, 5, 6, 0, 1]⟩]

/-- The networks of the lemmas of part 73 are well formed and occur in no representation. -/
theorem dead73 : ∀ p ∈ lemmas73.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas60.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code)),
       lemmas67.map (fun l => (l.n, l.code)),
       lemmas71.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (13, 26), (4, 22), (6, 25), (12, 16), (9, 21), (3, 5), (13, 5), (8, 36), (13, 3),
       (7, 27), (13, 30), (3, 4), (13, 15), (13, 28), (2, 7), (13, 6), (10, 30), (1, 2), (13, 29),
       (11, 37), (4, 4), (0, 8), (13, 19), (11, 25), (0, 5)])
    (imports :=
      [(4, 0o143000010430000330400004430), (6, 0o234210020133100410134003410120024410300113240),
       (6, 0o431210030311400440134001110430021430400133430),
       (6, 0o341440040113100310343001140230034320400314430),
       (6, 0o441130030443400330124001310310014240100433110),
       (6, 0o433440030234100420114004410320033140100313210),
       (5, 0o413100030141000110340004340300011340),
       (6, 0o412430030113400110341002140320034340300431240),
       (6, 0o431330030414400430234001120430043430300433440),
       (6, 0o334440040423100430431003230410034430100311110),
       (6, 0o344330040141400310134003310210041420300433140),
       (6, 0o334440040423400430431003230410034430100331110),
       (5, 0o313400040431000130410004430300031140),
       (6, 0o334420040423100430431003230410034430100211110),
       (6, 0o323440040343200240431004330410034430100321110),
       (6, 0o243410020341100340431004330410031430400111130),
       (6, 0o334430040423100430431003230410034430100411110),
       (5, 0o431400030411000430310001140400031130),
       (6, 0o234140020434100430431003430410013430400311130),
       (6, 0o443340030324400340341004240310043340100331110),
       (6, 0o143330010343200340411004330410044130300421140),
       (6, 0o314440040313100140234003120430034430300313440),
       (6, 0o313440040313100140234004120430034430300313440),
       (6, 0o431340030124400410143001210210043320100334110),
       (6, 0o431320030344100440311001340310043140300211140),
       (6, 0o311440040313100140234001120430034430300313440)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead60 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead67 <|
      CycleCode.dead_cons dead71 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
