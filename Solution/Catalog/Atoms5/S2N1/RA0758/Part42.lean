/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part20
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part30
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part35
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part40
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part41

/-!
# The refutation of $758_{1316}$, part 42
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 42. -/
def lemmas42 : List CycleCode.ChunkLemma :=
  [⟨6, 0o332420040213400420431002130410034430100231110, 0, 1, 2, 2, [0o00500643120,
    0o10003140526], [0, 0, 1]⟩,
   ⟨6, 0o441330030213400320234001120310044440300433140, 0, 1, 2, 4, [0o00400360452,
    0o20100050264, 0o31400263450, 0o21100040265, 0o41400060412, 0o51400263450], [0, 1, 2, 3, 4, 4,
    5, 3]⟩,
   ⟨6, 0o444310030243400320432003330410044430100132110, 0, 1, 2, 2, [0o60300406215,
    0o71100412065], [0, 1]⟩,
   ⟨6, 0o142320010121400310341002240310041340100231110, 0, 1, 2, 2, [0o100200052634,
    0o111203425601], [0, 1]⟩,
   ⟨6, 0o114340010443400130142003310120044310300332240, 0, 1, 1, 1, [0o121500623041,
    0o131200230641, 0o140200153640, 0o150500630241, 0o161200034651, 0o21200040631, 0o171200005631,
    0o200000530216, 0o210000530216, 0o221000320516, 0o231500650314, 0o241400563041, 0o20200010634,
    0o250000430156, 0o260200305641, 0o270000430156, 0o300000430156, 0o310100410365,
    0o320500653041, 0o330000430156, 0o341100410365, 0o40200002651, 0o350000032416, 0o150200203641,
    0o40200002641], [0, 0, 1, 2, 1, 3, 4, 3, 5, 5, 6, 7, 8, 6, 9, 7, 8, 6, 10, 7, 11, 6, 12, 12,
    12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 21, 23, 5, 21, 6, 24, 21, 24, 10, 21, 6, 12, 21,
    12, 24, 21, 24, 17, 21, 20]⟩,
   ⟨6, 0o311410040331400140133001410210031420300134140, 0, 1, 2, 4, [0o360100014563,
    0o371000051436, 0o171100004563, 0o401000015436, 0o350000005436, 0o40400060342, 0o410400160342,
    0o421100024163], [0, 1, 2, 3, 4, 5, 5, 6, 6, 2, 7, 7, 7]⟩]

/-- The networks of the lemmas of part 42 are well formed and occur in no representation. -/
theorem dead42 : ∀ p ∈ lemmas42.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 0), (13, 0), (8, 0), (3, 14), (7, 0), (3, 53), (12, 1), (11, 5), (2, 14), (13, 1),
       (3, 27), (5, 1), (4, 6), (12, 4), (5, 7), (7, 1), (9, 0), (2, 36), (0, 11), (0, 33),
       (0, 10), (0, 34), (0, 37), (0, 42), (0, 40), (0, 32), (9, 4), (0, 41), (0, 39), (10, 0),
       (12, 6), (3, 60), (3, 52), (1, 39), (6, 4)])
    (imports :=
      [(6, 0o142320010231400320341002440310041340100231110),
       (7, 0o321443040413320230441201130212034320210341120404222130),
       (5, 0o313400040123000110310004240300034140),
       (6, 0o321110040141200210243001320430011330400124430),
       (5, 0o213400020431000130410004430300031140),
       (6, 0o321110040441200230243001320430011330400124430),
       (6, 0o424330030211100220222003120430041230400412430),
       (6, 0o433140030412300430134004110210012420300343140),
       (6, 0o212130020214100120242002120230013320100412410),
       (7, 0o144313010212310320241403120424042330220141220104133210),
       (6, 0o321110040124100210243001220430013330400114430),
       (6, 0o124410010224300220143003210210033320400144130),
       (6, 0o431430030131400410232001420210031420400432130),
       (6, 0o214310020213400120234003120310044440300133140),
       (6, 0o241430020421300330314001240310031140400443130),
       (5, 0o412300030314000140310002140300043140),
       (6, 0o144320010214300320241003120130043310100241410),
       (6, 0o144330010214300320241003120130043310100441410),
       (6, 0o121340010241400220431001330410041430100331110),
       (6, 0o113140010314100140234004120340013440300313340),
       (6, 0o413140030314100140243004120430013330400314430),
       (6, 0o443130030241400320431004330410011430100431110),
       (6, 0o214340020313400140213003120410044130300334140),
       (6, 0o443130030241400320431004330410011430300431140),
       (6, 0o443130030241400320431004330410011430400431130),
       (6, 0o344410040331400340213003420410031130100134110),
       (6, 0o231310020141300410234001320340041440300143340),
       (6, 0o443140030241400320431004330410011430300331140),
       (6, 0o433310030441300430214004320310041140400143130),
       (5, 0o134200010314000440310003140100023110),
       (6, 0o431240030133400410413001430210024120400334130),
       (6, 0o134320010341400440134003310410041430400233130),
       (6, 0o314320040413400130414003130410044130100233110),
       (6, 0o334120040241400420431003330410011430300231140),
       (6, 0o143230010324100340134004210430023430300413440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
