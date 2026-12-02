/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part22
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part27
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part35
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part39
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part40
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part41
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part42
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part47
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part51
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part52

/-!
# The refutation of $2820_{3013}$, part 54
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 54. -/
def lemmas54 : List CycleCode.ChunkLemma :=
  [⟨7, 0o121412010441430240412101440342041130240142420402312440, 0, 1, 4, 4, [0o00000135427,
    0o10500715346], [0, 1]⟩,
   ⟨7, 0o141231010144340410314201430424024140120334210401424240, 0, 1, 4, 4, [0o00000035247,
    0o20607403562], [0, 0, 1]⟩,
   ⟨7, 0o422431040144430210312402430442044140210342420401342140, 0, 1, 4, 4, [0o00000135247,
    0o30303017645], [0, 1]⟩,
   ⟨7, 0o344323030241330420343404430212031420120233110103342210, 0, 1, 4, 1, [0o40400070345,
    0o50400274503, 0o61206352741, 0o70300057432, 0o100400672504, 0o111500752346, 0o120300427036,
    0o131100020674, 0o140100234670, 0o41200053762, 0o150500723450], [0, 1, 2, 0, 0, 3, 4, 5, 6, 7,
    8, 9, 7, 10]⟩,
   ⟨7, 0o442332040432210440444302340331032430240324320102131410, 0, 1, 1, 4, [0o160100431675,
    0o170200004763, 0o201200013742, 0o210206135740, 0o220000014567], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o111312010342410130244401420433032440440144340202143420, 0, 1, 4, 3, [0o231200651702,
    0o240100410276, 0o250300237106], [0, 1, 2]⟩,
   ⟨7, 0o442242040443330440342402430211023420120432110302341230, 0, 1, 4, 1, [0o260102134670,
    0o271300267410, 0o300100134672, 0o170000010247, 0o310500723540, 0o40300007523], [0, 1, 2, 1,
    3, 3, 3, 4, 5]⟩,
   ⟨7, 0o424212040344240230421104440313024230420121140302413230, 0, 1, 4, 1, [0o320500725043,
    0o260106145270, 0o330500714305, 0o170000010657, 0o201200003752], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o111311010324420130212301220432034140230142320401232340, 0, 1, 4, 4, [0o340501750463,
    0o240500721504], [0, 1]⟩,
   ⟨7, 0o421113040423120240443401240423013440440113240403243440, 0, 1, 4, 2, [0o351500745306,
    0o01000042367, 0o361500732041, 0o371100020471], [0, 1, 2, 2, 3, 3]⟩,
   ⟨7, 0o422333040444220240231402420443034340310321430203243120, 0, 1, 4, 4, [0o401100453071,
    0o40000065037, 0o410002163057, 0o421100405371, 0o430100040176, 0o360300267351], [0, 0, 1, 2,
    3, 4, 5]⟩]

/-- The networks of the lemmas of part 54 are well formed and occur in no representation. -/
theorem dead54 : ∀ p ∈ lemmas54.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code))])
    (refs :=
      [(19, 1), (16, 2), (18, 3), (14, 7), (4, 0), (5, 16), (16, 3), (11, 4), (7, 24), (5, 15),
       (11, 2), (1, 1), (7, 0), (3, 1), (16, 4), (13, 0), (1, 0), (12, 4), (19, 3), (2, 13),
       (19, 4), (19, 2), (18, 7), (15, 3), (18, 8), (7, 11), (15, 2), (2, 2), (9, 2), (5, 5),
       (10, 0), (0, 0), (2, 1), (6, 40), (17, 3), (8, 2)])
    (imports :=
      [(6, 0o442240040443300440412002440110023110300432130),
       (7, 0o443212040424330440442103240441024440410132440202311120),
       (7, 0o444223040231410420441204340414021440140241110203124420),
       (7, 0o244234020441430440432404440142021310240342420104342410),
       (5, 0o432100040243000320340002430200013420),
       (6, 0o341220030224300420243001220340024430200233420),
       (7, 0o422343040434210240143202310241034420410423440203121120),
       (6, 0o344220030224100420234004220340024330200214420),
       (6, 0o433340040424200340124003210320034230400424240),
       (6, 0o142210010143200410342002430240023420400122440),
       (6, 0o434340040422300340432004240230032320400432340),
       (5, 0o324400030244000220440004440200044420),
       (6, 0o243420020343200430434003440130043310400224340),
       (6, 0o442240040241200420342002430240021420300422430),
       (7, 0o311211030444340140322301430342024230240132420401432440),
       (5, 0o312100030244000120440002440200014420), (5, 0o244300020442000440210004420400032140),
       (7, 0o324242030324410230324104230341024230410444440302111130),
       (6, 0o131210010423400340444001240440023440200144420),
       (6, 0o112320010411300140234002120430031340400234340),
       (6, 0o444410040243100420442004440230043420300112330),
       (6, 0o444430040233100420344004330210043420200314120),
       (7, 0o124232010124130210322104230424024240120312210402314240),
       (6, 0o324130030244300220314004430340014130200334420),
       (7, 0o314242030124110110323204230424024240120413210302124230),
       (6, 0o431340040234200320431001340430034340400421340),
       (6, 0o134320010422300340434004240130032310400234340),
       (6, 0o134420010113200310413004140340043130400223440),
       (7, 0o444213040341240430231204420312021330120121110103422210),
       (6, 0o311430030444300140334001430210044320200334120),
       (6, 0o324430030424300240444004240440044440200334420),
       (5, 0o444400040444000440220004420300044230),
       (6, 0o434310040431300340234004320430031340400134340),
       (7, 0o334141030342240330234204420342012330240424420301422430),
       (6, 0o443210040324300430413003240340024130400133440),
       (5, 0o413200040243000120430003440200023320)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
