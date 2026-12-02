/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part21
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part22
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part27
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part30
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part32

/-!
# The refutation of $2820_{3013}$, part 33
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 33. -/
def lemmas33 : List CycleCode.ChunkLemma :=
  [⟨7, 0o244422020314310430343404130214044420430233140202144320, 0, 1, 4, 4, [0o00500715423,
    0o10200016725], [0, 1]⟩,
   ⟨7, 0o232341020321410330434402240444031340220444420301144230, 0, 1, 2, 4, [0o21100061573,
    0o31400071465, 0o20400071465], [0, 1, 2]⟩,
   ⟨7, 0o434134040421240340411204240324011130420321240404424240, 0, 1, 4, 4, [0o40103064572,
    0o31200060753], [0, 1]⟩,
   ⟨7, 0o324413030414430240144204110231044420210144320103321110, 0, 1, 1, 4, [0o50304317205,
    0o60506732140, 0o70300007541, 0o10100032671, 0o10100012473, 0o10100012573], [0, 1, 2, 3, 4, 3,
    5]⟩,
   ⟨7, 0o414233040223410120234104220444023340440344440303114430, 0, 1, 2, 4, [0o20400071254,
    0o11300057614, 0o21100051473], [0, 1, 2, 2]⟩,
   ⟨7, 0o311243030214230120442301140234024420340422330403334440, 0, 1, 2, 3, [0o100400270316,
    0o111400076512, 0o121607502314, 0o131200402716, 0o141000104237, 0o151000045027,
    0o160400270316, 0o170306427051, 0o200000052407, 0o111200042706, 0o211400270416,
    0o110200030726, 0o151000054027, 0o220202034765, 0o111200061704, 0o230300257410], [0, 1, 0, 0,
    1, 0, 0, 1, 0, 2, 2, 3, 1, 3, 4, 4, 4, 4, 4, 1, 4, 4, 5, 5, 6, 7, 8, 9, 10, 11, 5, 11, 10, 11,
    12, 12, 9, 8, 8, 9, 13, 14, 15, 14]⟩,
   ⟨7, 0o331214030342140330244401420433022440440114340204443420, 0, 1, 4, 3, [0o21400070265,
    0o20100060574, 0o30400070265], [0, 1, 2]⟩,
   ⟨7, 0o111133010443240140443401440443013440420323440103443210, 0, 1, 2, 3, [0o240100043276,
    0o241100043276, 0o250607013425, 0o260500742361, 0o270607103452, 0o300000005137,
    0o310000120347, 0o240100054376, 0o241100054376, 0o260500743261, 0o320100524376,
    0o331000123547, 0o341400275430], [0, 1, 0, 1, 2, 2, 3, 4, 5, 5, 6, 6, 6, 6, 7, 8, 9, 10, 11,
    11, 12, 12, 12]⟩,
   ⟨7, 0o112121010443420140444302440434013440240244320101234410, 0, 1, 3, 2, [0o350607104352,
    0o360100245076, 0o371000054267, 0o250607103425, 0o270607013452, 0o300000015037,
    0o310000021347, 0o400000234567, 0o411100324576, 0o421100352476, 0o431100352476,
    0o331000023547, 0o341400275431], [0, 0, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 6, 7, 8, 9, 10, 11,
    11, 12, 12]⟩,
   ⟨7, 0o431124040421330340424101240342011230420234440304312230, 0, 1, 4, 4, [0o150300027416,
    0o11400076054, 0o441200465721, 0o450100456170], [0, 1, 2, 3]⟩,
   ⟨7, 0o322442030124240210113202210413044140340423130402423440, 0, 1, 4, 4, [0o460406572341,
    0o470300627041], [0, 1]⟩]

/-- The networks of the lemmas of part 33 are well formed and occur in no representation. -/
theorem dead33 : ∀ p ∈ lemmas33.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code))])
    (refs :=
      [(19, 0), (3, 0), (20, 0), (2, 0), (18, 2), (7, 40), (18, 3), (5, 0), (1, 15), (9, 0),
       (13, 14), (4, 18), (14, 11), (15, 0), (1, 14), (12, 26), (11, 0), (4, 0), (18, 7), (19, 2),
       (0, 2), (7, 50), (8, 11), (7, 53), (15, 2), (19, 3), (4, 21), (17, 6), (17, 0), (7, 62),
       (1, 16), (1, 26), (10, 36), (10, 37), (4, 23), (4, 22), (16, 14), (8, 1), (18, 12), (6, 4)])
    (imports :=
      [(6, 0o414220040334100130341004330430024440200211320),
       (5, 0o244300020442000440210004420400032140), (5, 0o433300040444000340330003430200034320),
       (5, 0o444400040444000440220004420300044230),
       (7, 0o444233040424420440342104230411024440310342130303211130),
       (7, 0o142424010322110430421402240314042230140211110304144430),
       (7, 0o144123010234410420231104320241014320410241440203111120),
       (4, 0o444000040440000440400004440), (6, 0o142320010213200420443002140310033430400223140),
       (5, 0o432100040243000320340002430200013420),
       (7, 0o131221010241330320444201440324021430240234220301324430),
       (6, 0o241310020434200440123001310230034220400123340),
       (6, 0o432220040244300320443002440310024430200233120),
       (5, 0o324100030243000220430004440200013320),
       (6, 0o342320030213200420443002140310033430400223140),
       (7, 0o124334010413220240344304130243033420340324430204233420),
       (5, 0o423200040443000240320003430200023220),
       (6, 0o244230020312300430242004120310022430400332140),
       (7, 0o424324040432330240431104340412032340110231110304312130),
       (6, 0o434340040422300340432004240230032320400432340),
       (5, 0o441100040411000440110001110200011120),
       (7, 0o231311020134240310434201340444034340440124440301424430),
       (6, 0o112230010441300140414002440140021110300334430),
       (7, 0o322111030143240210344202430444013440440124440301424430),
       (5, 0o413200040243000120430003440200023320),
       (6, 0o414330040244100120342004430420034440300312230),
       (6, 0o344310030442100440411004440110032110300111130),
       (6, 0o443220040424300440441003240410024440200231120),
       (6, 0o324430030424300240444004240440044440200334420),
       (7, 0o231111020143420310342401430444013440440142440301244430),
       (6, 0o434110040431100340231004320310011330200111120),
       (6, 0o324120030421200240411004240110011110200221120),
       (7, 0o443213040443120440442103440411023440110112110203211120),
       (7, 0o442321040444130440423102440411034240110213110201311120),
       (6, 0o444130040242100420431004440110012310300311130),
       (6, 0o444130040242100420431004440110012310200311120),
       (7, 0o142432010243340420441302440412043440240331120402432440),
       (6, 0o434310040431300340234004320430031340400134340),
       (7, 0o334224030342120330214404420413022140110214110304243130),
       (6, 0o432240040441300340414002440240021120300434430)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
