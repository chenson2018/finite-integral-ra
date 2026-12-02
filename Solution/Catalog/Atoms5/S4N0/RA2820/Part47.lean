/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part11
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part21
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part41
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part43
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part45
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part46

/-!
# The refutation of $2820_{3013}$, part 47
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 47. -/
def lemmas47 : List CycleCode.ChunkLemma :=
  [⟨6, 0o122430010412300240144002110320042430400334240, 0, 1, 2, 4, [0o01300246351,
    0o11400060512, 0o21400365012, 0o30500623415, 0o40400061052, 0o50606103425, 0o61300246051], [0,
    1, 1, 2, 1, 3, 4, 5, 6, 4, 6]⟩,
   ⟨6, 0o422320040342400230211002420120032110300241230, 0, 1, 4, 1, [0o70000314506,
    0o101200315640, 0o40100054263, 0o111000314506, 0o121300316540, 0o131100541360, 0o141300326140,
    0o150500620534, 0o160300036452], [0, 1, 2, 3, 4, 5, 6, 6, 6, 7, 8]⟩,
   ⟨6, 0o432320040432400340413002340110032110300243130, 0, 1, 4, 1, [0o70000214506,
    0o171400064032, 0o200500654023, 0o210300006352, 0o111000214506, 0o131100541260,
    0o171200003645, 0o221100050364], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨6, 0o443210040324300430413003240340024130400133440, 0, 1, 4, 4, [0o231606310542,
    0o240500635024], [0, 1]⟩,
   ⟨6, 0o133240010112300310242003120320022430400432240, 0, 1, 4, 3, [0o10400061502,
    0o11200051604, 0o250400562410, 0o260203014652, 0o41400060152, 0o270503610425], [0, 1, 2, 0, 3,
    0, 2, 4, 1, 4, 5, 4, 4]⟩,
   ⟨6, 0o213320020241200120312003430140031110200222420, 0, 1, 3, 1, [0o301200425603,
    0o311100103562, 0o321100310265, 0o330500615302, 0o341400362150, 0o350000312056,
    0o361000310256, 0o371500615320, 0o401200315602, 0o411200153620, 0o420200032615,
    0o431400165302, 0o440500613502, 0o40100042063, 0o450200023615, 0o40100042065, 0o460300426351],
    [0, 1, 2, 3, 4, 5, 6, 7, 4, 6, 7, 8, 9, 10, 8, 10, 11, 12, 13, 13, 13, 14, 15, 16]⟩]

/-- The networks of the lemmas of part 47 are well formed and occur in no representation. -/
theorem dead47 : ∀ p ∈ lemmas47.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 0), (13, 0), (0, 2), (16, 0), (10, 0), (18, 0), (3, 1), (17, 0), (3, 11), (4, 10),
       (3, 13), (3, 12), (4, 1), (16, 1), (5, 4), (2, 0), (15, 2), (8, 0), (2, 1), (6, 9),
       (17, 1), (1, 1), (18, 3), (18, 4), (14, 7), (1, 17), (9, 18), (1, 13), (11, 27), (9, 20),
       (9, 19), (1, 14), (1, 15), (7, 14), (3, 26), (7, 15), (1, 16), (12, 14), (0, 21)])
    (imports :=
      [(6, 0o111320010441300140234001420340031330400234440),
       (5, 0o324100030243000220430004440200013320),
       (6, 0o434410040434100340243004320430044440200113320),
       (6, 0o231420020113200310442001140210043420400222140),
       (5, 0o423200040443000240320003430200023220),
       (7, 0o423422040442340240432303440412042340110232110202432120),
       (6, 0o133320010421300340324003230240031220400234440),
       (6, 0o132120010233100320442002340210013420400212140),
       (6, 0o133210010213200320243003120340023430400123440),
       (6, 0o123120010322100230443003240310012430400213140),
       (6, 0o123210010123200210234003220430023340400124340),
       (6, 0o423430040323400230112003210210043120400342140),
       (6, 0o321210030414300240134001110320024330400134240),
       (6, 0o441330040222400420214001220240032120300344430),
       (6, 0o144220010332200430344004330440022440200224420),
       (5, 0o244300020442000440210004420400032140),
       (6, 0o134320010422300340434004240130032310400234340),
       (5, 0o432100040243000320340002430200013420), (5, 0o324400030244000220440004440200044420),
       (7, 0o144133010124240410434204240124014310420324240303424230),
       (6, 0o134220010434300340134004310430024340200234320),
       (6, 0o431240040123400310132001210230023320400442340),
       (7, 0o241132020434420440232301320411014340310342130302231130),
       (7, 0o142123010344330430423202440324014230110233210303324130),
       (6, 0o432330040234200320131002310230034320300321330),
       (6, 0o312110030332400130132002310320012330300142230),
       (6, 0o132310010311200330423002140320031230200123220),
       (6, 0o142320010312100430123002110230032220400213340),
       (6, 0o221130020311200230124001110230011220300324330),
       (6, 0o132130010123100310432002240230013320200312320),
       (6, 0o132120010312100330432002140230012320200212320),
       (6, 0o142320010211300420123002110230031220400233340),
       (6, 0o114320010213100120132004110230033320400212340),
       (6, 0o211130020132300110423001340320012230400333240),
       (6, 0o243220020341100430213003420130021110300213330),
       (6, 0o121310010132400210132001310320032330400142240),
       (6, 0o122340010132100210123002310230032220400413340),
       (6, 0o423220040341300230411003440110021110300231130),
       (6, 0o442210040433100440411002340110023110300111130)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
