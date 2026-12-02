/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part20
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part21
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part22
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part24
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part34
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part35
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part39

/-!
# The refutation of $758_{1316}$, part 40
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 40. -/
def lemmas40 : List CycleCode.ChunkLemma :=
  [⟨6, 0o142320010231400320341002440310041340100231110, 0, 1, 2, 2, [0o00200231645,
    0o10303126045], [0, 1]⟩,
   ⟨6, 0o424330030211100220222003120430041230400412430, 0, 1, 2, 3, [0o20100025461,
    0o30100203461, 0o40100020461, 0o41100010462], [0, 1, 2, 2, 3]⟩,
   ⟨6, 0o314410040133100110231003420220034420100111210, 0, 1, 4, 4, [0o41200052614,
    0o50400361540, 0o61400061540, 0o70300026543, 0o61400064150, 0o101104510263, 0o110300416253,
    0o121100524061, 0o41100045061, 0o130500614025, 0o140005430216, 0o151400065413, 0o160100132465,
    0o170004521306, 0o201500625140, 0o210400364510, 0o220400265140, 0o230301306524,
    0o240500612453, 0o250201350624, 0o241400162540, 0o260205402631], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 0, 11, 2, 12, 4, 13, 14, 7, 8, 9, 15, 16, 17, 4, 18, 16, 1, 19, 4, 20, 16, 11, 21, 4,
    20]⟩,
   ⟨6, 0o331130040212400420341001140310012340100431110, 0, 1, 2, 2, [0o271300056132,
    0o301300506132, 0o311300516432, 0o321000312056, 0o330500643120], [0, 1, 2, 3, 4, 4]⟩,
   ⟨6, 0o214310020213400120234003120310044440300133140, 0, 1, 2, 4, [0o151300006513,
    0o151400060412, 0o340000504216], [0, 0, 1, 1, 2]⟩,
   ⟨6, 0o221340020443100230214001320310044140100313110, 0, 1, 2, 2, [0o350300316450], [0]⟩,
   ⟨6, 0o431240030133400410413001430210024120400334130, 0, 1, 2, 2, [0o361000023546,
    0o370300536042, 0o151400060532, 0o401400062403, 0o410200504632], [0, 1, 2, 3, 2, 4]⟩]

/-- The networks of the lemmas of part 40 are well formed and occur in no representation. -/
theorem dead40 : ∀ p ∈ lemmas40.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code))])
    (refs :=
      [(20, 0), (20, 1), (19, 2), (5, 4), (15, 0), (18, 6), (8, 0), (16, 0), (6, 10), (3, 8),
       (2, 4), (18, 5), (20, 2), (13, 0), (4, 47), (4, 46), (19, 4), (19, 3), (5, 0), (17, 0),
       (10, 6), (11, 5), (14, 3), (7, 25), (7, 26), (9, 1), (12, 7), (7, 4), (19, 14), (19, 15),
       (1, 62), (0, 121), (13, 1), (19, 16)])
    (imports :=
      [(7, 0o111232010433420130442301430214024320310432140102243110),
       (7, 0o434123030421140430314203240234011120320213440104323210),
       (6, 0o441230030311400340413001130410021130300434140),
       (6, 0o321340040212300220212001120210042120300342140),
       (5, 0o313400040123000110310004240300034140),
       (6, 0o331110040421300430341001240310011340100141110),
       (5, 0o331400040431000430410001430100031110), (5, 0o134200010314000440310003140100023110),
       (7, 0o341441040313410340124301110231034220120333410301141240),
       (6, 0o333410040323400440134004210320034440100133210),
       (6, 0o341130040321200340134001210310011440300423140),
       (6, 0o433140030412300430134004110210012420300343140),
       (7, 0o311444040113340110123301110214034220210344120303343140),
       (5, 0o213400020431000130410004430300031140),
       (7, 0o112141010424330130214102220413013130140343110301414340),
       (7, 0o433113030441130430222104320413011230140112110404414330),
       (6, 0o143340010423200330341004240310044340100321110),
       (6, 0o411310030334300140431001430410043430100141110),
       (6, 0o232420020141300410431002330410031430100241110),
       (7, 0o413324030111210110412104130321041140430222230403111430),
       (6, 0o424310030243400220432003330410044430100132110),
       (7, 0o431324030113210410144301110421044330210223220403141130),
       (7, 0o314414040131130110241103420222031320340111240303412340),
       (6, 0o321110040214100220222001120430013230400112430),
       (6, 0o441410030211100320222001120430031230400112430),
       (6, 0o124410010224300220143003210210033320400144130),
       (6, 0o341330040311200340114001110320041140400423230),
       (6, 0o332420040221400420431002230410031430100231110),
       (6, 0o124340010314200240134003110340043440300323340),
       (6, 0o123240010244100220212004320210023120400312130),
       (6, 0o134420010413400430314003140310034140100233110),
       (6, 0o344410040331400340214003420310031140300133140),
       (5, 0o412300030314000140310002140300043140),
       (6, 0o444310030324100340213003220430043130400114430)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
