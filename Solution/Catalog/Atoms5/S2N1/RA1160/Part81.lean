/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1160.Base
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part23
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part27
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part47
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part53
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part71
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part75
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part78
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part79

/-!
# The refutation of $1160_{1316}$, part 81
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1160

open Cslib.RelationAlgebra

/-- The lemmas of part 81. -/
def lemmas81 : List CycleCode.ChunkLemma :=
  [⟨7, 0o322141040223420220143402210213014320310334140101234110, 0, 1, 2, 2, [0o00201640752,
    0o11100024671], [0, 1, 1]⟩,
   ⟨7, 0o412143030322110140331202240432012430320311440304122240, 0, 1, 3, 3, [0o21200045712,
    0o31100002571, 0o40100251674, 0o50607032516, 0o31400075216, 0o60400075216, 0o70300137426,
    0o100000251647, 0o21200045713, 0o31100003571, 0o110000360217, 0o120000032617, 0o130000060317],
    [0, 1, 1, 2, 3, 4, 5, 6, 1, 1, 7, 3, 0, 0, 1, 1, 1, 1, 8, 9, 9, 9, 9, 10, 11, 10, 11, 10, 11,
    10, 12, 11, 10, 11]⟩,
   ⟨7, 0o411234030322110140332101240423022430230412220403114430, 0, 1, 4, 4, [0o21200045702,
    0o31100012570, 0o141400072563, 0o150607123506, 0o31400075306, 0o21200045703, 0o31100013570,
    0o160000261307, 0o170100216370, 0o130000061207], [0, 1, 1, 2, 3, 4, 2, 3, 1, 1, 2, 3, 0, 1, 1,
    1, 1, 5, 5, 6, 6, 6, 6, 7, 8, 7, 8, 7, 8, 7, 9, 8, 7, 8]⟩,
   ⟨7, 0o324141040124310210232403220242013420240342320101132310, 0, 1, 2, 2, [0o200306437215],
    [0]⟩,
   ⟨7, 0o124144010231330220242203420211011320220342120303421240, 0, 1, 1, 2, [0o21400072063,
    0o210100516473, 0o20400072053, 0o220100621370], [0, 0, 1, 2, 2, 3]⟩,
   ⟨7, 0o232424020243120420123102310231034220130214410303211440, 0, 1, 2, 2, [0o230200162743],
    [0]⟩,
   ⟨7, 0o434321030232230420433403430221042420120224210401431230, 0, 1, 2, 2, [0o11400075423,
    0o240006341527, 0o130000042567], [0, 0, 1, 2]⟩]

/-- The networks of the lemmas of part 81 are well formed and occur in no representation. -/
theorem dead81 : ∀ p ∈ lemmas81.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas71.map (fun l => (l.n, l.code)),
       lemmas75.map (fun l => (l.n, l.code)),
       lemmas78.map (fun l => (l.n, l.code)),
       lemmas79.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 4), (4, 3), (5, 0), (8, 0), (3, 5), (9, 12), (7, 24), (6, 33), (3, 7), (1, 22), (0, 9),
       (8, 1), (2, 1), (9, 13), (1, 29), (0, 32), (9, 21), (10, 0), (8, 43), (9, 29), (9, 30)])
    (imports :=
      [(7, 0o341234040213310320422401130221024220120442210303131240),
       (5, 0o413400030224000120430004230200033420), (5, 0o311400040212000120410001130300032140),
       (5, 0o214300020214000120410003130400043130),
       (6, 0o231140020134300410341001440310013340100341110),
       (7, 0o411333030221440120423201230231041220130434410304321440),
       (6, 0o312440040313400140213002120310034140300334140),
       (6, 0o441430030144200310213001320310033140100424110),
       (6, 0o231410020133400410314001440130034110400133430),
       (6, 0o224340020314100240243003120340043340400314330),
       (6, 0o224430020423400230134003210430034430400433430),
       (5, 0o324200040243000220340003340400024330),
       (6, 0o331430040143100410224001320420034230100413210),
       (7, 0o411333030221440120323201240231041220130434410304321440),
       (6, 0o223340020314100240243004120340043340400314330),
       (6, 0o223430020423400230134004210430034430300433440),
       (7, 0o243143020213210320324204140123014210230323220404124430),
       (6, 0o312430040322100140224002220320032240300413240),
       (6, 0o144340010224200320123003210310043240100324110),
       (7, 0o434211030212440420413203130422022130220134220101322210),
       (7, 0o432434030324240440323202240212033220210424120303322140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead71 <|
      CycleCode.dead_cons dead75 <|
      CycleCode.dead_cons dead78 <|
      CycleCode.dead_cons dead79 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1160
