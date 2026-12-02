/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part16
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part25
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part28
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part32
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part39
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part40
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part42
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part44

/-!
# The refutation of $758_{1316}$, part 45
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 45. -/
def lemmas45 : List CycleCode.ChunkLemma :=
  [⟨6, 0o113340010313100140123004110230044220100314410, 0, 1, 4, 4, [0o01200020615,
    0o10500615204, 0o20200305614, 0o30500612504, 0o40400065024, 0o50500612504, 0o61000514306,
    0o40200030654, 0o70500615203, 0o41200003645, 0o100300416203, 0o110100052460, 0o120400060254,
    0o111100002465, 0o130400361204, 0o110000052416, 0o140500612504, 0o150400060254,
    0o150200005623, 0o160500612504, 0o171100025064, 0o120200030654, 0o170100005264,
    0o200500612504, 0o151400062054], [0, 1, 2, 0, 3, 4, 0, 5, 6, 0, 7, 8, 0, 3, 4, 9, 10, 10, 11,
    12, 11, 9, 13, 14, 14, 15, 16, 17, 18, 19, 20, 18, 21, 15, 17, 22, 23, 7, 15, 16, 17, 22, 9,
    20, 24]⟩,
   ⟨6, 0o311340040412300130321001140210042220300341140, 0, 1, 1, 1, [0o210400165402,
    0o220400364052, 0o230400261450, 0o111200001645, 0o240100041265, 0o250100041265,
    0o110200051640, 0o120400064502, 0o260300546230, 0o40400064502, 0o271300016503, 0o41300046320,
    0o210000425106, 0o301400364052, 0o271300016502, 0o41400065402, 0o311100015264, 0o321400261405,
    0o101100015264], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 10, 5, 11, 11, 11, 9, 12, 13, 14, 3, 15,
    16, 6, 17, 14, 18, 3, 15, 16, 6, 17, 10, 18]⟩,
   ⟨6, 0o121310010211100220434001130340041440300113340, 0, 1, 4, 2, [0o330200010652,
    0o120400060124, 0o340200025614, 0o350300026105, 0o110100021460, 0o111100001462], [0, 0, 1, 0,
    2, 3, 4, 4, 5, 5, 2, 3, 4, 4, 4]⟩,
   ⟨6, 0o121310010211100220334001140340041440300113340, 0, 1, 4, 2, [0o330200010652,
    0o120400060124, 0o340200025614, 0o350300026105, 0o110100021460, 0o111100001462], [0, 0, 1, 0,
    2, 3, 4, 4, 5, 5, 2, 3, 4, 4, 4]⟩,
   ⟨6, 0o131440010243200420413001330410034130100324110, 0, 1, 2, 2, [0o361400060532,
    0o370000250136, 0o351300026145], [0, 1, 0, 2]⟩,
   ⟨6, 0o141340010234300320142001410420043330100342210, 0, 1, 3, 2, [0o00400060514,
    0o400606403521], [0, 1]⟩,
   ⟨6, 0o341340040314300340242001120430043330100342410, 0, 1, 3, 2, [0o410200205614,
    0o00400060512, 0o361400065402, 0o421300516204, 0o430200451602, 0o440204520613], [0, 1, 2, 3,
    1, 4, 5, 1, 2]⟩,
   ⟨6, 0o211310020421300130314001240310041140400143130, 0, 1, 2, 2, [0o450100254163,
    0o460000254136], [0, 1]⟩]

/-- The networks of the lemmas of part 45 are well formed and occur in no representation. -/
theorem dead45 : ∀ p ∈ lemmas45.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 1), (1, 2), (10, 4), (1, 5), (5, 0), (1, 6), (11, 4), (8, 5), (3, 3), (9, 0), (18, 0),
       (1, 1), (1, 4), (18, 1), (0, 105), (18, 2), (1, 3), (17, 3), (16, 3), (2, 27), (2, 13),
       (2, 29), (6, 10), (12, 0), (8, 9), (3, 4), (2, 14), (12, 1), (16, 2), (13, 0), (7, 0),
       (17, 4), (19, 1), (17, 5), (1, 37), (14, 16), (15, 3), (4, 12), (19, 2)])
    (imports :=
      [(5, 0o412300030314000140310002140300043140),
       (6, 0o441310030421400330341001240310041340100131110),
       (6, 0o311240040341100140431001330410021430400311130),
       (6, 0o414340030241400120431003330410041430100331110),
       (5, 0o331400040431000430410001430100031110),
       (6, 0o414330030241400120431003330410041430100431110),
       (6, 0o411330030321400140413001230410041130300434140),
       (6, 0o431340030421200430341001240310041340400321130),
       (6, 0o341130040321200340134001210310011440400423130),
       (5, 0o313400040123000110310004240300034140), (5, 0o321400040431000230410001430100031110),
       (6, 0o121340010443100230214001320310044140100313110),
       (6, 0o441340030241400320431001330410041430100331110),
       (5, 0o344400040431000330410003430100031110),
       (6, 0o441330030241400320431001330410041430100431110),
       (5, 0o344100040341000340310003340400011130),
       (6, 0o441310030241400320431001330410041430100131110),
       (6, 0o142320010121400310341002240310041340100231110),
       (6, 0o331130040212400420341001140310012340100431110),
       (6, 0o321110040124100210243001220430013330400114430),
       (6, 0o441130030213400320214001120310014140400433130),
       (6, 0o441130030213400320214001120310014140300433140),
       (6, 0o331140040414300430441001130410013330100341110),
       (5, 0o134200010314000440310003140100023110),
       (6, 0o441140030212400320431001130410012430100331110),
       (6, 0o341130040321200340134001210310011440300423140),
       (6, 0o321110040141200210243001320430011330400124430),
       (5, 0o324400040413000230410003130100034110),
       (6, 0o314410040133100110231003420220034420100111210),
       (5, 0o334100040234000420340003440100013310), (5, 0o213400020431000130410004430300031140),
       (6, 0o114340010443400130142003310120044310300332240),
       (7, 0o341412040321340340232101220314031440130142110402313430),
       (6, 0o311410040331400140133001410210031420300134140),
       (6, 0o441340030241400320431001330410041430300331140),
       (6, 0o444310030324100340213003220430043130400114430),
       (7, 0o413443030143340110344204340312034340210343120304322140),
       (7, 0o114323010123340110232103220134044410210242420304313140),
       (7, 0o114332010123430110231303220143044410120431310402444230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
