/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part11
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part22
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part33
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part39
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part40
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part41
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part42
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part43
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part46
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part47

/-!
# The refutation of $2820_{3013}$, part 48
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 48. -/
def lemmas48 : List CycleCode.ChunkLemma :=
  [⟨7, 0o211112020424430140442401240434014440420142340102344210, 0, 1, 2, 3, [0o00100043276,
    0o01100043276, 0o11607342165, 0o21500723460, 0o30000004157, 0o40100314276, 0o21500724360,
    0o51607104235, 0o61000031427, 0o70000034527, 0o100400375241], [0, 1, 0, 1, 2, 3, 4, 4, 5, 6,
    5, 6, 7, 7, 8, 8, 8, 9, 9, 10, 10]⟩,
   ⟨7, 0o444343040432340440442204340431032440110432310203421120, 0, 1, 1, 4, [0o110200205746,
    0o101500754362, 0o121100043672, 0o130300007643, 0o71000234567, 0o140300357601, 0o150400172640,
    0o161000001367], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨7, 0o442342040442210440443302440411032440210423120302131130, 0, 1, 1, 4, [0o170500705261,
    0o200000420617, 0o160000001567, 0o120100054376, 0o151400173640, 0o210203145706,
    0o120100054673, 0o130300007654], [0, 1, 2, 3, 4, 2, 5, 6, 7]⟩,
   ⟨7, 0o442241040431210440414302340234021120340424330201134420, 0, 1, 4, 4, [0o70500714562,
    0o221502764351], [0, 1]⟩,
   ⟨7, 0o211131020242430120433401440424012340120343210401344240, 0, 1, 4, 4, [0o230400476125,
    0o240400075132], [0, 1, 1]⟩,
   ⟨7, 0o111141010243130120433401440414013340120413110201344220, 0, 1, 4, 4, [0o250006524037,
    0o260106524073, 0o270106542073, 0o300006452037, 0o310607420563, 0o320607052463,
    0o331100504273], [0, 1, 2, 3, 4, 5, 6, 6]⟩,
   ⟨7, 0o311212030234140120443301340444024440220113420302434230, 0, 1, 4, 2, [0o340500703165,
    0o350607053426, 0o361200253760, 0o370300037165, 0o401102563074, 0o150300237506,
    0o410502761350, 0o111000513607, 0o161200062753], [0, 1, 2, 3, 0, 4, 5, 2, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 48 are well formed and occur in no representation. -/
theorem dead48 : ∀ p ∈ lemmas48.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (6, 49), (7, 11), (12, 2), (21, 1), (6, 50), (14, 3), (13, 6), (13, 0), (22, 0),
       (1, 0), (3, 0), (18, 3), (14, 0), (16, 0), (22, 4), (4, 8), (11, 7), (19, 5), (22, 5),
       (2, 0), (19, 6), (19, 7), (21, 6), (21, 5), (17, 11), (17, 12), (8, 3), (22, 2), (10, 41),
       (20, 1), (5, 1), (9, 21), (15, 10)])
    (imports :=
      [(5, 0o441100040411000440110001110200011120),
       (7, 0o121231010442130240431401440414022340140311110301344430),
       (6, 0o112230010441300140414002440140021110300334430),
       (5, 0o413200040243000120430003440200023320),
       (7, 0o414222040344310130243104420411024440110233110202111120),
       (7, 0o231311020134240310434201340444034340440124440301424430),
       (6, 0o414330040244100120342004430420034440300312230),
       (6, 0o443220040424300440441003240410024440200231120),
       (6, 0o324430030424300240444004240440044440200334420),
       (6, 0o122430010412300240144002110320042430400334240),
       (5, 0o444400040444000440220004420300044230), (4, 0o444000040440000440400004440),
       (6, 0o324130030244300220314004430340014130200334420),
       (6, 0o414220040334100130341004330430024440200211320),
       (5, 0o312100030244000120440002440200014420),
       (6, 0o133240010112300310242003120320022430400432240),
       (6, 0o434340040132300310231004320420032340400431240),
       (7, 0o144312010324340430423404240414034240140133110202444420),
       (7, 0o431312040234140320434401340444034340220114420302444230),
       (6, 0o213320020241200120312003430140031110200222420),
       (5, 0o244300020442000440210004420400032140),
       (7, 0o111112010323410130324101230444013240440144440202114420),
       (7, 0o111131010323140130321401230444013240440311440201444420),
       (7, 0o111121010233140120342401330214013420440212140301444430),
       (7, 0o111113010234420120334101330241014320440144440303211430),
       (7, 0o214223020342140130231404420314022330140211110103444410),
       (7, 0o421233040324140230321401230314024230140311110103444410),
       (6, 0o232140020434400340244002320140014410200444420),
       (6, 0o432320040432400340413002340110032110300243130),
       (7, 0o423114040443220240324303430441013240410124440204231120),
       (6, 0o441330040222400420214001220240032120300344430),
       (6, 0o443240040341300430212003420110021110300432130),
       (7, 0o434314040224330320134104210424034340420134240304314230),
       (7, 0o322442030124240210113202210413044140340423130402423440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
