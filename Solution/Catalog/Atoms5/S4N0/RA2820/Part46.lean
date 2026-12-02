/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part11
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part21
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part38
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part40
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part41
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part44
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part45

/-!
# The refutation of $2820_{3013}$, part 46
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 46. -/
def lemmas46 : List CycleCode.ChunkLemma :=
  [⟨7, 0o423422040442340240432303440412042340110232110202432120, 0, 1, 4, 1, [0o01300237056,
    0o11400675023, 0o20105634072, 0o31100304672, 0o41500712305, 0o50200030756, 0o60100063075,
    0o70400673415, 0o100200214750], [0, 1, 2, 3, 4, 5, 6, 4, 7, 8]⟩,
   ⟨7, 0o414222040344310130243104420411024440110233110202111120, 0, 1, 1, 4, [0o110000465217,
    0o120003125647], [0, 1]⟩,
   ⟨7, 0o313342030122430110143203210244032420440443440402324440, 0, 1, 4, 3, [0o130607026514,
    0o140607106345, 0o150100645170, 0o160001206547, 0o170100250476, 0o200400070132, 0o51200026715,
    0o51200005716, 0o61100060571], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨7, 0o241132020434420440232301320411014340310342130302231130, 0, 1, 1, 4, [0o110500745132,
    0o210300647251, 0o220300017243, 0o230000305417, 0o51400075123, 0o241000305417, 0o51200012754,
    0o251100450371, 0o61100041275], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8]⟩,
   ⟨7, 0o142123010344330430423202440324014230110233210303324130, 0, 1, 4, 1, [0o230000213407,
    0o261400573401, 0o101200214730, 0o271300047231, 0o51400073052, 0o241000213407, 0o301300217430,
    0o251100431270, 0o311100463570, 0o110500743025, 0o210300647530, 0o51200005734, 0o321100463570,
    0o00500742530, 0o220300007542, 0o61100040573], [0, 1, 1, 2, 3, 4, 4, 5, 5, 5, 6, 7, 7, 8, 9,
    10, 11, 11, 12, 13, 14, 14, 15]⟩,
   ⟨7, 0o111113010234420120334101330241014320440144440303211430, 0, 1, 1, 3, [0o331000054317,
    0o340000051437, 0o350607534216, 0o360607243561, 0o370200143750, 0o400607243561,
    0o410607243516, 0o51200034712, 0o340000031247, 0o400607534261, 0o410607534216,
    0o130607524310], [0, 0, 0, 1, 1, 1, 2, 3, 4, 4, 5, 6, 7, 7, 8, 8, 8, 9, 10, 11, 11, 11]⟩,
   ⟨7, 0o111121010233140120342401330214013420440212140301444430, 0, 1, 3, 1, [0o331000045307,
    0o350607435206, 0o360607253460, 0o340000050437, 0o370200053741, 0o51200035702, 0o400607253460,
    0o410607253406, 0o340000030257, 0o400607435260, 0o410607435206, 0o130607425301], [0, 0, 0, 1,
    2, 3, 3, 3, 4, 4, 5, 5, 6, 7, 8, 8, 8, 9, 10, 11, 11, 11]⟩]

/-- The networks of the lemmas of part 46 are well formed and occur in no representation. -/
theorem dead46 : ∀ p ∈ lemmas46.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 11), (12, 0), (7, 26), (0, 3), (8, 2), (1, 0), (1, 1), (3, 4), (2, 11), (16, 2),
       (17, 3), (17, 5), (17, 7), (8, 5), (17, 6), (2, 0), (4, 0), (12, 9), (9, 0), (18, 0),
       (5, 10), (2, 12), (14, 1), (3, 6), (2, 13), (10, 2), (2, 8), (13, 0), (11, 0), (15, 13),
       (15, 15), (6, 2), (15, 16), (15, 14)])
    (imports :=
      [(6, 0o431340040234200320431001340430034340400421340),
       (6, 0o243420020343200430434003440130043310400224340),
       (7, 0o444422040322140430423404240343042230410213440202443120),
       (6, 0o342240030234100420342002330240024420300412430),
       (6, 0o134420010113200310413004140340043130400223440),
       (5, 0o244300020442000440210004420400032140), (5, 0o324400030244000220440004440200044420),
       (6, 0o432240040441300340414002440240021120300434430),
       (6, 0o133210010213200320243003120340023430400123440),
       (6, 0o134320010422300340434004240130032310400234340),
       (7, 0o144422010132340410424304340434042240140234310202434420),
       (7, 0o424231040423420240324404230341023230410344440301241130),
       (7, 0o341231030444340440242301420313024430120332110101433210),
       (6, 0o134420010133200310413004340340043130400223440),
       (7, 0o444433040432420440232404320311042330120342110303241230),
       (6, 0o244230020312300430242004120310022430400332140),
       (5, 0o434400040444000340440004440200044420),
       (6, 0o421230040134200210234001320430024340400324340),
       (5, 0o432100040243000320340002430200013420),
       (6, 0o132120010233100320442002340210013420400212140),
       (6, 0o123120010322100230443003240310012430400213140),
       (6, 0o423430040323400230112003210210043120400342140),
       (6, 0o442220040314100430443002140320024430200213220),
       (6, 0o341420030134200410321001330210044220300221130),
       (6, 0o123210010123200210234003220430023340400124340),
       (6, 0o442130040313200430424002140120013210400324240),
       (6, 0o442430040313200430424002140120043210400324240),
       (5, 0o324100030243000220430004440200013320), (5, 0o423200040443000240320003430200023220),
       (7, 0o124132010324410230324104230341014230410344440102111110),
       (7, 0o142133010324140430321402230314014230140311110103444410),
       (6, 0o443430040322100430431003240110042310200311120),
       (7, 0o124223010324140230321404230314024230140211110103444410),
       (7, 0o124233010324410230324104230341024230410344440103111110)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
