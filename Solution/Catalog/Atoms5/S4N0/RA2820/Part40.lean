/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part21
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part30
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part33
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part34
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part35
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part37
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part38
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part39

/-!
# The refutation of $2820_{3013}$, part 40
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 40. -/
def lemmas40 : List CycleCode.ChunkLemma :=
  [⟨7, 0o444433040432120440242404320314042430420312140303244230, 0, 1, 4, 4, [0o01100315276,
    0o11200064752], [0, 1]⟩,
   ⟨7, 0o443133040422440440432403240213012320440342140303443430, 0, 1, 4, 1, [0o20500724506,
    0o31400074602, 0o40100064075, 0o00300317524, 0o50200510723, 0o60500730246, 0o71500754260,
    0o31300057602], [0, 1, 2, 3, 3, 4, 5, 6, 7]⟩,
   ⟨7, 0o423421040442330240311403430442042140410231440301342130, 0, 1, 4, 4, [0o101206154703,
    0o110501745630, 0o120100453071, 0o131000315647, 0o140200045761], [0, 1, 2, 2, 3, 4]⟩,
   ⟨7, 0o314434030242320120124304410424042240120334210404234240, 0, 1, 4, 4, [0o150404071352,
    0o161404176302], [0, 1, 1]⟩,
   ⟨7, 0o341432030442130440232401420314042330140312110302344430, 0, 1, 2, 1, [0o171000205437,
    0o201000060547, 0o210000064057, 0o140000062507, 0o220100462075, 0o230106045273,
    0o211400072605, 0o240200010743, 0o30400070346], [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 7]⟩,
   ⟨7, 0o434321040232410320424204340441032240410244440301121130, 0, 1, 4, 4, [0o250300047215,
    0o260400072615], [0, 0, 1, 1]⟩,
   ⟨7, 0o224413020343140230433404440414043340140113110203444420, 0, 1, 4, 4, [0o261400175602],
    [0, 0]⟩,
   ⟨7, 0o244234020441430440432404440142021310240342420104342410, 0, 1, 2, 2, [0o271607643510,
    0o301000645327, 0o310400473521, 0o320607234560, 0o310400475321], [0, 1, 2, 2, 3, 4]⟩,
   ⟨7, 0o323444030311120230444403140442041440240414420304242430, 0, 1, 2, 2, [0o331100642375,
    0o240400076412, 0o341100532470, 0o240400074612, 0o350000016407, 0o360400573412,
    0o310100352470, 0o370100412375, 0o30000021467, 0o400200263705], [0, 1, 2, 1, 3, 4, 3, 4, 5, 1,
    6, 1, 7, 8, 9]⟩,
   ⟨7, 0o422133040432410240234102320341012330410344440303111130, 0, 1, 1, 2, [0o410100325671],
    [0]⟩,
   ⟨7, 0o212423020324140130321402230314044230140211110303444430, 0, 1, 2, 1, [0o410100342670],
    [0]⟩,
   ⟨7, 0o214223020342140130231404420314022330140211110103444410, 0, 1, 2, 1, [0o410100243670],
    [0]⟩,
   ⟨7, 0o421233040324140230321401230314024230140311110103444410, 0, 1, 2, 1, [0o410100435670],
    [0]⟩,
   ⟨7, 0o124132010324410230324104230341014230410344440102111110, 0, 1, 1, 2, [0o410100453671],
    [0]⟩,
   ⟨7, 0o124233010324410230324104230341024230410344440103111110, 0, 1, 1, 2, [0o410100453671],
    [0]⟩,
   ⟨7, 0o142133010324140430321402230314014230140311110103444410, 0, 1, 2, 1, [0o410100324670],
    [0]⟩,
   ⟨7, 0o124223010324140230321404230314024230140211110103444410, 0, 1, 2, 1, [0o410100453670],
    [0]⟩]

/-- The networks of the lemmas of part 40 are well formed and occur in no representation. -/
theorem dead40 : ∀ p ∈ lemmas40.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code))])
    (refs :=
      [(20, 0), (1, 0), (18, 1), (2, 0), (4, 0), (22, 1), (10, 12), (7, 3), (9, 18), (9, 17),
       (6, 1), (22, 0), (8, 0), (21, 3), (19, 2), (12, 11), (13, 0), (11, 0), (16, 2), (21, 4),
       (23, 0), (14, 0), (22, 4), (17, 7), (5, 52), (20, 1), (15, 9), (5, 56), (6, 11), (13, 3),
       (22, 5), (3, 22), (0, 12), (22, 6)])
    (imports :=
      [(6, 0o122240010144200210324002430240024220300424430),
       (5, 0o444400040444000440220004420300044230),
       (6, 0o232410020324100330444002240440044440300114430),
       (5, 0o244300020442000440210004420400032140), (5, 0o434400040444000340440004440200044420),
       (6, 0o442220040314100430443002140320024430200213220),
       (6, 0o243340020324300430443003240310034430400433140),
       (6, 0o232140020434400340244002320140014410200444420),
       (7, 0o343112030214240420412403140342014130420122440302442230),
       (7, 0o413243040213340120423403140443023240310433430203443120),
       (6, 0o434310040431300340234004320430031340400134340),
       (6, 0o442220040231400420443002340310021430200243120),
       (5, 0o432100040243000320340002430200013420),
       (7, 0o324122030444220240431104440231014320440221340202211420),
       (7, 0o441123040423410440324101230444013240440244440303114430),
       (6, 0o432220040244300320443002440310024430200233120),
       (5, 0o324100030243000220430004440200013320), (5, 0o423200040443000240320003430200023220),
       (6, 0o434340040422300340432004240230032320400432340),
       (7, 0o243421020434240440431203340234044320430221340401424340),
       (5, 0o312100030244000120440002440200014420), (5, 0o324200030342000230420004440400022240),
       (6, 0o411310040314300130342001130240034420400132440),
       (7, 0o111133010443240140443401440443013440420323440103443210),
       (7, 0o442343040434320440442102340411034440110432110203211120),
       (6, 0o144320010133200410414004340140033110200224420),
       (7, 0o313112030131240110444203340444011440230124420402424340),
       (7, 0o444333040342120430441204440411032440110311110303221130),
       (6, 0o112230010441300140414002440140021110300334430),
       (5, 0o443200040243000420430003440200023320),
       (6, 0o213110020312100130444003140440012440200114420),
       (6, 0o444130040242100420431004440110012310200311120),
       (6, 0o443410040314300430121003110230044220200131320),
       (6, 0o332440030214400320444002140330044430200444320)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
