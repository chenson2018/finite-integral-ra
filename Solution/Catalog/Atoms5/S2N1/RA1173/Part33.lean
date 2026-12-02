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
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part23
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part25
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part28
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part29
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part30

/-!
# The refutation of $1173_{1316}$, part 33
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 33. -/
def lemmas33 : List CycleCode.ChunkLemma :=
  [⟨7, 0o331414040311440440242101120244031320230132320103313410, 0, 1, 2, 3, [0o01200436715,
    0o11400372154, 0o21200436715, 0o31400073415, 0o40200612703, 0o50200216703, 0o60000005317,
    0o71104653271, 0o100200216703, 0o110004653217], [0, 1, 1, 2, 3, 3, 4, 5, 6, 6, 6, 7, 8, 9, 6,
    6, 6]⟩,
   ⟨7, 0o134143010232410420142103410132012310240332420304112340, 0, 1, 3, 3, [0o120500765210,
    0o130400076513, 0o141400375210, 0o60000005017, 0o150500765201, 0o161500732146, 0o171000540367,
    0o200000305467, 0o31400075416, 0o60000004067, 0o210000031467, 0o31400075210, 0o221306127540,
    0o231500702164, 0o240607451206, 0o250500765210, 0o260607452160, 0o271000604127], [0, 1, 2, 3,
    3, 3, 4, 5, 6, 3, 3, 4, 7, 0, 8, 9, 4, 10, 9, 11, 8, 9, 12, 13, 9, 14, 15, 13, 9, 11, 11, 11,
    16, 15, 17, 6, 11, 8, 9, 14, 15, 10, 9]⟩,
   ⟨7, 0o442213030411340330222302120431021230420142430404341230, 0, 1, 1, 2, [0o60300007065,
    0o300105146372, 0o310200524713, 0o320500716250], [0, 1, 0, 2, 3, 0]⟩,
   ⟨7, 0o224311020321130240211103220114041110220111120301413240, 0, 1, 3, 3, [0o10200614705,
    0o331100105476, 0o60100005170, 0o340100431270, 0o350400174305, 0o361000351207, 0o370100213576,
    0o400607461530, 0o370100213476, 0o410505713604, 0o420500714305, 0o430200320761,
    0o441500714305, 0o451100014375, 0o460100014675, 0o360100431270], [0, 1, 2, 2, 2, 0, 1, 3, 3,
    3, 3, 4, 4, 5, 6, 2, 7, 8, 5, 5, 6, 2, 2, 9, 5, 5, 2, 2, 10, 10, 2, 11, 2, 12, 12, 13, 14, 15,
    15, 15, 15, 15]⟩]

/-- The networks of the lemmas of part 33 are well formed and occur in no representation. -/
theorem dead33 : ∀ p ∈ lemmas33.map (fun l => (l.n, l.code)), code.Good p :=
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
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 1), (6, 41), (3, 2), (4, 0), (6, 31), (3, 5), (9, 0), (14, 41), (1, 39), (14, 43),
       (0, 31), (10, 19), (0, 33), (1, 10), (7, 17), (2, 45), (2, 21), (1, 28), (10, 44),
       (14, 29), (11, 26), (2, 2), (11, 27), (13, 6), (14, 44), (8, 28), (5, 32), (12, 14),
       (5, 31), (7, 0), (5, 27), (2, 42), (14, 14), (15, 6), (7, 34), (6, 1), (7, 23), (1, 41),
       (2, 39)])
    (imports :=
      [(6, 0o231230020113100410214001120420024130400413230),
       (6, 0o123120010143100210214004320420014130400213230),
       (6, 0o234230020113100410214003120420024130400413230),
       (5, 0o134300010231000420230003420400041430),
       (6, 0o141410010241300320132001310240031420300142340),
       (6, 0o231320020141300410241001320240041320300241340), (4, 0o143000010430000330400004430),
       (7, 0o332312040413110430111302110243044120220111320402144230),
       (6, 0o232320020141300410241002320240041320300241340),
       (7, 0o442421030314130340114102110243033120220213320401414230),
       (6, 0o211340020114300110241001120240043320300341340),
       (5, 0o413300030144000110430004330400043430),
       (6, 0o331420040114300410231001120230033420400241430),
       (6, 0o231430020113400410214001120420034130400433230),
       (6, 0o414130030141400110241003320240011320300431340),
       (6, 0o214130020113100110234003120430014430300413440),
       (6, 0o241340020114300310214001120420043130400343230),
       (6, 0o241430020313400340234001120430034430300433440),
       (7, 0o311144040234240120424301430233013220210323420103344110),
       (6, 0o334330040433100430214003420420044130400413230),
       (7, 0o433441030224140420421104230233033220410311430401314130),
       (6, 0o234340020114300410241003120240043320300341340),
       (7, 0o134314010242410420241103320214042320330131140303113440),
       (6, 0o443140030134400310231004420230013420400331430),
       (7, 0o343141040214230320323204140242013220240324320101422310),
       (6, 0o144310010214300320422003130220043220400142230),
       (6, 0o211310020134400110243001420120043310400134230),
       (6, 0o411310030314100140422001130220043220400112230),
       (6, 0o211310020114400110243001120120043310400134230),
       (6, 0o411310030114100110214001120420043130400113230),
       (6, 0o211310020114400110243001120220043320400134230),
       (6, 0o211240020114100110213001120320023140300314240),
       (7, 0o413114030214210120124104110113013210230123120403114430),
       (7, 0o112233010311430140113102110342021140120434310104412210),
       (6, 0o314410040113100110214003120420034130400113230),
       (6, 0o143310010224200320314004240130043110100123410),
       (6, 0o414310030114100110213003120320043140300114240),
       (6, 0o314430040113100110213003120320034140300414240),
       (6, 0o411340030114100110214001120420043130400313230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
