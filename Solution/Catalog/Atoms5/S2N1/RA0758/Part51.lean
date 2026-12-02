/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part41
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part48
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part49
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part50

/-!
# The refutation of $758_{1316}$, part 51
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 51. -/
def lemmas51 : List CycleCode.ChunkLemma :=
  [⟨6, 0o143110010311100340122004110430011230400112430, 0, 1, 3, 2, [0o00300356124,
    0o10100412065, 0o21100012560, 0o31400060124, 0o40300136524, 0o51200053642, 0o60200001624,
    0o70100001462, 0o71100021460, 0o100100003462], [0, 1, 2, 3, 3, 2, 4, 1, 2, 3, 3, 5, 6, 6, 6,
    7, 7, 7, 8, 8, 8, 7, 7, 7, 9, 9, 9]⟩,
   ⟨6, 0o321410040233100220314001440310034140100113110, 0, 1, 2, 2, [0o60200041650], [0]⟩,
   ⟨6, 0o441340030221400320431001230410041430100331110, 0, 1, 2, 2, [0o60200031620], [0, 0]⟩,
   ⟨6, 0o441330030221400320431001230410041430100431110, 0, 1, 2, 2, [0o111400065320,
    0o60200031620], [0, 1]⟩,
   ⟨6, 0o223340020323400240121004210210044220300331140, 0, 1, 1, 1, [0o71200014650,
    0o71200015640, 0o121000015406, 0o101200012650, 0o31000025106, 0o31000034106, 0o101200013640,
    0o60000004516, 0o70200004651, 0o60000005416, 0o130500653401, 0o70200005641, 0o130500642501,
    0o120000005416], [0, 1, 2, 3, 4, 3, 1, 5, 0, 6, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
   ⟨6, 0o221310020423400230312001240340044140300132340, 0, 1, 4, 2, [0o140305046123,
    0o150505634210, 0o70300026510, 0o160405062413], [0, 1, 2, 3]⟩,
   ⟨6, 0o344230040334200340234003420340023440100423310, 0, 1, 2, 2, [0o60000054026,
    0o60000054036], [0, 1]⟩,
   ⟨6, 0o344110040133200310143003410410014330100124110, 0, 1, 2, 2, [0o170300316254,
    0o200200412653, 0o210000312456, 0o221300416253, 0o21400065314, 0o230200231654], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨6, 0o431310030441200430143001310410041330300124140, 0, 1, 2, 2, [0o170300216345,
    0o101400065342, 0o241300516243, 0o251300156243, 0o260300216345], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o114340010314200140234003120340043440300323340, 0, 1, 2, 2, [0o270505604312], [0]⟩]

/-- The networks of the lemmas of part 51 are well formed and occur in no representation. -/
theorem dead51 : ∀ p ∈ lemmas51.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code)),
       lemmas50.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 21), (11, 2), (5, 1), (10, 0), (1, 19), (4, 0), (12, 0), (6, 0), (5, 0), (7, 0),
       (8, 0), (11, 3), (9, 2), (13, 1), (13, 0), (11, 5), (0, 122), (3, 21), (0, 123), (11, 6),
       (1, 37), (2, 23), (11, 7), (13, 5)])
    (imports :=
      [(6, 0o312140040213100120214002120310014140100313110),
       (6, 0o111310010342100140314001340310042140400113130),
       (5, 0o412300030314000140310002140300043140), (5, 0o321400040431000230410001430100031110),
       (6, 0o221310020331400240214001420310041140100133110),
       (5, 0o331400040431000430410001430100031110), (5, 0o334100040231000420320003440100011210),
       (5, 0o313400040123000110310004240300034140), (5, 0o213400020431000130410004430300031140),
       (5, 0o134200010314000440310003140100023110), (5, 0o334100040234000420340003440100013310),
       (6, 0o332110040224300420412002230430013130400142430),
       (7, 0o121312010344320240332401340213043420410142130402234130),
       (7, 0o222131020314230240331202140234013420340421440301423340),
       (7, 0o121232010433420230442301430234024320340432440102243310),
       (6, 0o421310030231400220234001420340041440300133340),
       (6, 0o331410040321300440431001230410031430400141130),
       (6, 0o411310030341200140434001330410041430400123130),
       (6, 0o444310030241400320431003330410041430300131140),
       (6, 0o144340010423100330214003220340044140300313340),
       (6, 0o441340030241400320431001330410041430300331140),
       (6, 0o324140040413400230441003130410014330300331140),
       (6, 0o441310030231400320234001420340041440300133340),
       (7, 0o141134010231220320234301420341011440320423340403241230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_cons dead50 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
