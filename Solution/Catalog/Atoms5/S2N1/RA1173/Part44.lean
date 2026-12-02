/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part24
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part25
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part27
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part28
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part31
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part32
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part34
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part38
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part39
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part41
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part42

/-!
# The refutation of $1173_{1316}$, part 44
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 44. -/
def lemmas44 : List CycleCode.ChunkLemma :=
  [⟨6, 0o221310020341100240413001330140041110400114330, 0, 1, 2, 1, [0o00500632510,
    0o10500635201], [0, 0, 1]⟩,
   ⟨6, 0o114340010214300120121003110430043230100341410, 0, 1, 2, 4, [0o21200401625,
    0o30400065214, 0o41400362514, 0o50500605214, 0o60000243516], [0, 1, 2, 3, 4, 1]⟩,
   ⟨6, 0o141430010134100310213001420320033140300414240, 0, 1, 2, 2, [0o00500624351,
    0o71200025614], [0, 1]⟩,
   ⟨6, 0o421430030211300220431001130410031430300441140, 0, 1, 1, 2, [0o101500624351,
    0o110200342615, 0o00500632401, 0o10500634210], [0, 1, 2, 2, 2, 3, 3]⟩,
   ⟨6, 0o441310030311300340121001110430041230400141430, 0, 1, 2, 4, [0o120100135462,
    0o131100201465, 0o01500612340, 0o141300126405, 0o70200014602, 0o150400064215, 0o160200542610,
    0o171100201465, 0o11500613204, 0o201100143562], [0, 1, 2, 2, 3, 4, 4, 5, 6, 7, 8, 8, 3, 5, 9,
    7]⟩,
   ⟨6, 0o243430020123100310134004210210034420300413140, 0, 1, 3, 2, [0o210300306214,
    0o220400260314, 0o230500630412, 0o241100023165, 0o70200004613, 0o250400263014, 0o260400063452,
    0o271000310256, 0o300100402163], [0, 1, 1, 1, 2, 3, 4, 5, 5, 3, 6, 7, 8, 4]⟩,
   ⟨7, 0o111334010224120120421301230234043220410411430103243110, 0, 1, 1, 2, [0o310300007043,
    0o320500764231, 0o331400170534, 0o341400170534, 0o350200436701, 0o361400671425,
    0o371200123760, 0o400501705234, 0o410000456127, 0o420500705243, 0o430300237160,
    0o441200246731, 0o450000356127, 0o460607624503, 0o470500764231], [0, 0, 1, 2, 3, 1, 3, 4, 5,
    4, 6, 4, 6, 7, 8, 9, 6, 10, 10, 11, 12, 11, 13, 14, 8, 3, 14, 3]⟩,
   ⟨7, 0o124413010321420240213203220324031140310134240104223110, 0, 1, 1, 2, [0o310300007063,
    0o500501734056, 0o511200205714, 0o520000265347, 0o531001203547], [0, 1, 0, 2, 2, 3, 0, 2, 4,
    0, 4]⟩]

/-- The networks of the lemmas of part 44 are well formed and occur in no representation. -/
theorem dead44 : ∀ p ∈ lemmas44.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code))])
    (refs :=
      [(27, 22), (27, 23), (25, 4), (8, 13), (27, 19), (8, 15), (20, 4), (4, 0), (1, 39), (0, 25),
       (8, 9), (13, 4), (23, 47), (24, 22), (10, 42), (10, 21), (6, 39), (17, 14), (27, 24),
       (26, 27), (7, 33), (27, 21), (16, 8), (12, 27), (18, 17), (14, 0), (1, 37), (5, 27),
       (5, 28), (27, 35), (15, 1), (16, 7), (9, 23), (1, 33), (11, 28), (15, 4), (3, 2), (2, 3),
       (22, 6), (2, 41), (27, 32), (21, 0), (9, 34), (19, 25)])
    (imports :=
      [(6, 0o341120040421300330114001210310011140400243130),
       (6, 0o344210040243100320113003310410024130300114140),
       (6, 0o431110030123400410443001230420014330400134230),
       (6, 0o234140020434100430431003430410013430300311140),
       (6, 0o111220010423400130431001230410024430400231130),
       (6, 0o243430020341400340431004330410031430300431140),
       (6, 0o113440010214100120124004110320033240300313240),
       (5, 0o134300010231000420230003420400041430),
       (6, 0o232320020141300410241002320240041320300241340),
       (6, 0o242320020141300310241002320240041320300241340),
       (6, 0o241330020344100340431001330410043430100411110),
       (6, 0o431110030432100430143001410340012340400114330),
       (6, 0o441330030314100340124001110440043230100413310),
       (6, 0o244310020334100340113003410410043130400114130),
       (6, 0o413310030141300110443004330420041330400144230),
       (6, 0o431310030432100430143001410340042340400114330),
       (6, 0o123440010443100230431004330410034430400311130),
       (6, 0o411310030314100140422001130220043220400112230),
       (6, 0o311220040412300130341001140310022340400241130),
       (6, 0o341240040413100330141001110320024340200311220),
       (6, 0o143430010124300310434004230240033420300443340),
       (6, 0o311220040342300140431001330410022430400241130),
       (6, 0o331410040124300410131001210220033420300141240),
       (6, 0o431430030424200430134001210330033440100423410),
       (6, 0o123110010143300210241004320240014320300141340), (4, 0o143000010430000330400004430),
       (6, 0o232320020131300410241002420240041320300241340),
       (6, 0o211310020114400110243001120220043320400134230),
       (6, 0o211310020134400110243001420220043320400134230),
       (6, 0o411310030114300110243001120120043310100144210),
       (6, 0o341410040213100320141001110220034320400111230),
       (6, 0o432310030243100420113002310410044130300114140),
       (7, 0o211341020114130110213401120422043130220314220301432240),
       (6, 0o211240020114100110334001140320023440300313240),
       (6, 0o144310010214300320422003130220043220400142230),
       (6, 0o234410020231400420231003420410031430400131130),
       (6, 0o234230020113100410214003120420024130400413230),
       (6, 0o213240020114100110334004140320023440300313240),
       (7, 0o341413040311410340231201120234031420220131420304123240),
       (6, 0o234320020131300410241003420240041320300241340),
       (7, 0o224131020311410240242303120242011320240432320101142310),
       (6, 0o113410010211200120134004110210031420300123140),
       (7, 0o142321010314140340142302110231043320230212420401341430),
       (7, 0o312432040131130110422102430223031220440412230102414310)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
