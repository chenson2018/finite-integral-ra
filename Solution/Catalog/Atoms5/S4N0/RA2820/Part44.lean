/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part30
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part35
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part37
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part38
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part39
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part40
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part41
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part42
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part43

/-!
# The refutation of $2820_{3013}$, part 44
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 44. -/
def lemmas44 : List CycleCode.ChunkLemma :=
  [⟨7, 0o413413040214340120213403120213044120120133110203443220, 0, 1, 4, 1, [0o00400675430,
    0o10400074501, 0o20400571340, 0o30100002573, 0o40000640537, 0o31300057604], [0, 1, 2, 2, 1, 3,
    4, 5]⟩,
   ⟨7, 0o341434030422340440344201230243042420430334440104423310, 0, 1, 4, 2, [0o50200630745,
    0o60306347250, 0o70005062417, 0o100200640753, 0o110200013745, 0o120300617435, 0o131402574631,
    0o141200632715, 0o151000035647, 0o160200042761, 0o161100042671, 0o170300007642], [0, 1, 2, 3,
    4, 5, 2, 6, 7, 8, 9, 10, 9, 11, 9, 10, 9]⟩,
   ⟨7, 0o241113020124430410231401220444014340440141440203344420, 0, 1, 4, 3, [0o200300647102,
    0o210607031256, 0o220500731256], [0, 1, 0, 1, 2]⟩,
   ⟨7, 0o144422010132340410424304340434042240140234310202434420, 0, 1, 4, 4, [0o231300257104,
    0o150100051674, 0o30300037605, 0o160100063472, 0o170300007643], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o113132010442130140442403440432012440440312340402342440, 0, 1, 4, 3, [0o241000164507,
    0o251000531427, 0o260500732041, 0o160100020471, 0o170300007420], [0, 1, 1, 2, 2, 3, 3, 3, 4,
    4]⟩,
   ⟨7, 0o424231040423420240324404230341023230410344440301241130, 0, 1, 1, 2, [0o271000216537,
    0o300000065317, 0o241400274013, 0o310607123456], [0, 1, 2, 0, 3]⟩,
   ⟨7, 0o444433040432420440232404320311042330120342110303241230, 0, 1, 4, 1, [0o320000312407,
    0o330000524107, 0o340400673214, 0o350000324107, 0o361400074362, 0o370506725341,
    0o241400275163, 0o401400073461], [0, 1, 1, 2, 3, 1, 4, 5, 6, 7]⟩,
   ⟨7, 0o341231030444340440242301420313024430120332110101433210, 0, 1, 4, 1, [0o410204032751,
    0o420101530472, 0o330100432670, 0o430401675024, 0o150200015743, 0o441100043075], [0, 1, 2, 3,
    4, 5]⟩]

/-- The networks of the lemmas of part 44 are well formed and occur in no representation. -/
theorem dead44 : ∀ p ∈ lemmas44.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code))])
    (refs :=
      [(24, 1), (11, 0), (2, 1), (3, 0), (22, 2), (6, 12), (23, 1), (18, 2), (17, 3), (0, 11),
       (22, 3), (21, 3), (22, 0), (20, 0), (1, 0), (5, 0), (19, 4), (23, 2), (7, 30), (22, 1),
       (24, 0), (15, 3), (12, 0), (10, 11), (11, 3), (16, 3), (4, 25), (4, 0), (8, 25), (4, 24),
       (13, 0), (9, 16), (15, 0), (16, 4), (23, 4), (14, 9), (3, 1)])
    (imports :=
      [(6, 0o441330040222400420214001220240032120300344430),
       (5, 0o324100030243000220430004440200013320),
       (6, 0o431240040123400310132001210230023320400442340),
       (5, 0o244300020442000440210004420400032140),
       (6, 0o134320010422300340434004240130032310400234340),
       (6, 0o142430010313200430424002140120043210400324240),
       (7, 0o143434010312230430144203110124042410230324220404324340),
       (7, 0o432433040432140340443202340441042440410313440203421120),
       (6, 0o443310040214300420443003140310034430200133120),
       (6, 0o134240010424300340132004210320024330400432240),
       (6, 0o324130030244300220314004430340014130200334420),
       (7, 0o314434030242320120124304410424042240120334210404234240),
       (6, 0o143220010314300430443003140340024430200233420),
       (5, 0o312100030244000120440002440200014420), (5, 0o444400040444000440220004420300044230),
       (4, 0o444000040440000440400004440), (6, 0o411310040314300130342001130240034420400132440),
       (7, 0o443212040424330440442103240441024440410132440202311120),
       (7, 0o442433040234210420442102340441044440410322440203111120),
       (6, 0o331430030324100330443001240340044430200313420),
       (6, 0o231420020113200310442001140210043420400222140),
       (6, 0o414330040244100120342004430420034440300312230),
       (6, 0o324430030424300240444004240440044440200334420),
       (6, 0o432220040244300320443002440310024430200233120),
       (5, 0o443200040243000420430003440200023320),
       (7, 0o244113020444430440323204430324014230420143240403324240),
       (6, 0o132120010123100310323002230420013240400213240),
       (6, 0o244230020312300430242004120310022430400332140),
       (6, 0o144340010231300420312004330130031110200432320),
       (6, 0o321130030312300230242001120310012430400332140),
       (5, 0o324200030342000230420004440400022240),
       (7, 0o144443010313310430233104120344043330210433420203114120),
       (6, 0o414220040334100130341004330430024440200211320),
       (7, 0o324242030324410230324104230341024230410444440302111130),
       (7, 0o311211030444340140322301430342024230240132420401432440),
       (7, 0o313112030131240110444203340444011440230124420402424340),
       (5, 0o324400030244000220440004440200044420)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
