/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part44
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part724
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1271
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1416
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2190
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2202
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2344
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2453
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2464
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2485
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2486
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2486. -/
def lemmas2486 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413442340433244140431333340413143340141421110242433420134311410, 0, 1, 3, 4,
    [0x01043012568, 0x11045713068, 0x20435687401, 0x30514806375, 0x40638765410, 0x51100001485,
    0x61112053486, 0x70786375410, 0x81157431086, 0x91114023586], [0, 1, 2, 3, 4, 5, 6, 6, 7, 8,
    9]⟩,
   ⟨8, 0o443323140334233430131443310432434340141221310233342420113441310, 0, 1, 4, 3,
    [0xa1131045786, 0xb1107451386, 0xc0043710568, 0xd0500807345, 0x10035417068, 0x31513806745,
    0x21475684301, 0x71786745310, 0x41678465310, 0xe1023751068, 0x50100001385], [0, 1, 2, 3, 4, 5,
    6, 7, 8, 9, 10, 9]⟩,
   ⟨8, 0o144313310231442420334444330431331340414144340323441130132434210, 0, 1, 4, 3,
    [0x30504815327, 0xa0140127385, 0x81172430185, 0xb0113270485, 0x20437582410, 0x40638257401,
    0x51100010487, 0xc1024301758, 0x70785327401, 0xd1500814372, 0x11047203158], [0, 1, 2, 2, 3, 3,
    4, 5, 6, 7, 8, 9, 10]⟩]

/-- The networks of the lemmas of part 2486 are well formed and occur in no representation. -/
theorem dead2486 : ∀ p ∈ lemmas2486.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas44.map (fun l => (l.n, l.code)),
       lemmas724.map (fun l => (l.n, l.code)),
       lemmas1271.map (fun l => (l.n, l.code)),
       lemmas1416.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2190.map (fun l => (l.n, l.code)),
       lemmas2202.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2344.map (fun l => (l.n, l.code)),
       lemmas2453.map (fun l => (l.n, l.code)),
       lemmas2464.map (fun l => (l.n, l.code)),
       lemmas2471.map (fun l => (l.n, l.code)),
       lemmas2485.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 19), (1, 1), (10, 23), (12, 0), (11, 19), (4, 5), (3, 7), (10, 21), (9, 17), (0, 17),
       (5, 17), (8, 20), (6, 13), (7, 22), (3, 10)])
    (imports :=
      [(8, 0o314134430131444110134344310243311320121344410334433230144431310),
       (8, 0o344314430144433410234334420313334330144144110344333430143334410),
       (8, 0o331441430411433340143441110213441420332443130131343310143442310),
       (8, 0o341442330113434410311141130413343140344441130432313440134434310),
       (8, 0o143344110214143420413233140434434140433413340314424330113343110),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o214343320311132130411434140433331140314411330443343140132334410),
       (8, 0o122114310344344230434412440132314310433134340314442330134133110),
       (8, 0o134443310432413340341144330314442430133441110433114340133443310),
       (8, 0o412343340113344110314432130113233110444434140333443430134324310),
       (8, 0o313443330123444110331343230141443310344441430133431410134444310),
       (8, 0o133113410434433340123143310344414230344143430333314430143444310),
       (8, 0o432413240341344330314412430143341110434134440333443330124134310),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o121242410443133240341311430334423430144411310432334440143144310)])
    (CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead724 <|
      CycleCode.dead_cons dead1271 <|
      CycleCode.dead_cons dead1416 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2190 <|
      CycleCode.dead_cons dead2202 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2344 <|
      CycleCode.dead_cons dead2453 <|
      CycleCode.dead_cons dead2464 <|
      CycleCode.dead_cons dead2471 <|
      CycleCode.dead_cons dead2485 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
