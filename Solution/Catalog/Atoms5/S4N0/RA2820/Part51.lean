/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part30
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part39
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part43
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part44
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part47
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part48
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part49

/-!
# The refutation of $2820_{3013}$, part 51
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 51. -/
def lemmas51 : List CycleCode.ChunkLemma :=
  [⟨7, 0o412313040144340110314202430424034140120134210403424240, 0, 1, 4, 4, [0o00200204736,
    0o11300247630], [0, 1]⟩,
   ⟨7, 0o431232040414430340142101110324024430420342240402314240, 0, 1, 4, 4, [0o00200413726,
    0o20200431726, 0o11300437621], [0, 1, 2]⟩,
   ⟨7, 0o233111020444220340341403430241014420340121430201241420, 0, 1, 4, 4, [0o31100352170,
    0o40200063751, 0o51500702465, 0o61100315270, 0o70400072053, 0o40200064750, 0o101100310576,
    0o110400072450], [0, 0, 0, 1, 2, 3, 3, 3, 4, 4, 5, 6, 7, 7]⟩,
   ⟨7, 0o444223040231410420441204340414021440140241110203124420, 0, 1, 1, 1, [0o121104632075,
    0o130101632470], [0, 1]⟩,
   ⟨7, 0o132234010141230310342402430244021420440322440404344440, 0, 1, 3, 4, [0o121101302475,
    0o140000314657, 0o150607134605, 0o40300057214, 0o71200034706, 0o161100063470], [0, 1, 2, 3, 3,
    4, 5]⟩,
   ⟨7, 0o244131020441430440412104440342011130240342420401312440, 0, 1, 4, 4, [0o170502743651,
    0o200101534672, 0o210506701435], [0, 1, 2]⟩,
   ⟨7, 0o432114040443230340424202440441013240410124440304321130, 0, 1, 4, 4, [0o220303217640,
    0o60300147056], [0, 1]⟩,
   ⟨7, 0o124232010124130210322104230424024240120312210402314240, 0, 1, 4, 4, [0o230400273605,
    0o240400072563, 0o250500760243], [0, 1, 2, 0, 2]⟩,
   ⟨7, 0o314242030124110110323204230424024240120413210302124230, 0, 1, 4, 4, [0o240400672503,
    0o260200154763], [0, 1]⟩,
   ⟨7, 0o311214030324410130324101230341024230410144440304111130, 0, 1, 1, 2, [0o270300357462],
    [0]⟩]

/-- The networks of the lemmas of part 51 are well formed and occur in no representation. -/
theorem dead51 : ∀ p ∈ lemmas51.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code))])
    (refs :=
      [(13, 0), (11, 0), (13, 1), (3, 1), (8, 0), (1, 4), (11, 3), (0, 0), (6, 0), (2, 0),
       (12, 1), (12, 0), (10, 6), (10, 5), (0, 1), (5, 9), (12, 2), (4, 0), (12, 3), (7, 5),
       (13, 2), (9, 1), (3, 2), (12, 5)])
    (imports :=
      [(6, 0o211430020244300120331001430310044330200331120),
       (6, 0o122430010412300240144002110320042430400334240),
       (6, 0o121430010233100220443001340340043430200313420),
       (6, 0o434310040431300340234004320430031340400134340),
       (5, 0o312100030244000120440002440200014420),
       (6, 0o432240040441300340414002440240021120300434430),
       (6, 0o443210040324300430413003240340024130400133440),
       (5, 0o244300020442000440210004420400032140),
       (6, 0o414220040334100130341004330430024440200211320),
       (5, 0o434400040444000340440004440200044420),
       (7, 0o444343040432340440442204340431032440110432310203421120),
       (7, 0o211112020424430140442401240434014440420142340102344210),
       (7, 0o444433040432420440232404320311042330120342110303241230),
       (7, 0o424231040423420240324404230341023230410344440301241130),
       (5, 0o324400030244000220440004440200044420),
       (7, 0o313112030131240110444203340444011440230124420402424340),
       (7, 0o442342040442210440443302440411032440210423120302131130),
       (7, 0o213442020443420140412303440244043120440442440402234440),
       (7, 0o442241040431210440414302340234021120340424330201134420),
       (6, 0o142240010314200430442002140210024420300422130),
       (6, 0o423240040124300210424003240120024210400434240),
       (6, 0o441330040222400420214001220240032120300344430),
       (6, 0o134420010113200310413004140340043130400223440),
       (7, 0o111141010243130120433401440414013340120413110201344220)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
