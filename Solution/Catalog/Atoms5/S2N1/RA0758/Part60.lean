/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part54
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part56
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part57
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part59

/-!
# The refutation of $758_{1316}$, part 60
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 60. -/
def lemmas60 : List CycleCode.ChunkLemma :=
  [⟨5, 0o131400010141000410230001320300031440, 0, 1, 3, 3, [0o00200021504, 0o10000340215,
    0o21500510243, 0o30400154023, 0o41100201354, 0o51200014532, 0o61400050423, 0o71400050423,
    0o101500512043, 0o111000002315, 0o120200021534, 0o110100004352, 0o130400052403,
    0o140100042053, 0o151500502134, 0o111100024350, 0o141100040253, 0o131400050423], [0, 1, 2, 0,
    3, 4, 5, 0, 6, 7, 8, 9, 9, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
   ⟨5, 0o321400040431000230410001430400031130, 0, 1, 2, 2, [0o160100142053], [0]⟩,
   ⟨5, 0o331400040133000410310001440200034120, 0, 1, 3, 4, [0o171100003154, 0o200200204513,
    0o210000031245, 0o220500510342, 0o230100241053, 0o240000031245, 0o250500510342,
    0o110000030215, 0o260000021345, 0o271000014325, 0o300100241053, 0o310100421053,
    0o320100241053, 0o330500510342, 0o340100421053, 0o350100410352, 0o170300015032,
    0o360500510342, 0o370100421053, 0o400100421053, 0o410500510342, 0o421300035402,
    0o431400050213], [0, 1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 0, 8, 9, 10, 11, 12, 13, 14, 15, 0, 16, 16,
    16, 17, 18, 19, 20, 21, 22, 22]⟩,
   ⟨5, 0o413100030234000120340004440300013340, 0, 1, 2, 4, [0o441000430215, 0o01300005412,
    0o450100103254, 0o430100010452, 0o460100013250], [0, 1, 2, 3, 4, 3]⟩]

/-- The networks of the lemmas of part 60 are well formed and occur in no representation. -/
theorem dead60 : ∀ p ∈ lemmas60.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas54.map (fun l => (l.n, l.code)),
       lemmas56.map (fun l => (l.n, l.code)),
       lemmas57.map (fun l => (l.n, l.code)),
       lemmas59.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (12, 0), (0, 124), (12, 1), (7, 13), (5, 0), (8, 0), (2, 0), (0, 125), (4, 0),
       (0, 34), (8, 1), (8, 2), (0, 32), (12, 4), (5, 1), (10, 8), (10, 9), (1, 35), (10, 10),
       (12, 8), (0, 123), (12, 9), (9, 0), (10, 11), (12, 11), (12, 10), (0, 41), (12, 12),
       (10, 12), (1, 36), (12, 14), (12, 13), (0, 42), (6, 0), (11, 1), (12, 15), (12, 16),
       (11, 0)])
    (imports :=
      [(5, 0o213400020431000130410004430300031140),
       (6, 0o111410010431300130443001430210031320400144130),
       (6, 0o431410030421400430341001240310031340100131110),
       (6, 0o413230030241400120431004330410021430100431110),
       (6, 0o421130030314400240431001130410013430300431140),
       (5, 0o134200010314000440310003140100023110), (5, 0o321400040431000230410001430100031110),
       (5, 0o331400040431000430410001430100031110),
       (6, 0o413440030241400120431004330410031430100331110),
       (5, 0o313400040123000110310004240300034140),
       (6, 0o443130030241400320431004330410011430100431110),
       (5, 0o344400040431000330410003430100031110), (5, 0o344100040341000340310003340400011130),
       (6, 0o344410040331400340213003420410031130100134110),
       (6, 0o134240010244300420143003310210023320400344130),
       (5, 0o324400040413000230410003130100034110),
       (6, 0o141310010332400340213001420410042130400134130),
       (6, 0o421330030314100240413001130410043130300414140),
       (6, 0o441310030241400320431001330410041430300131140),
       (6, 0o431110030141300410234001320340011440400143330),
       (6, 0o421330030314300240413001130410043130300444140),
       (6, 0o444310030241400320431003330410041430300131140),
       (6, 0o124330010314300240413003130410043130300444140),
       (5, 0o133400010443000430110004310400034130),
       (6, 0o431310030141300410234001320340041440400143330),
       (6, 0o314330040313100140234003120340044440400413330),
       (6, 0o431310030144300410234001320340043440400143330),
       (6, 0o443140030241400320431004330410011430300331140),
       (6, 0o314330040313100140234003120340044440300413340),
       (6, 0o143430010243400320431004330410034430400431130),
       (6, 0o444130030241400320431003330410011430300431140),
       (6, 0o314330040314100140234003120340043440400413330),
       (6, 0o314430040314100140234003120340033440400413330),
       (6, 0o443130030241400320431004330410011430300431140),
       (5, 0o334100040234000420340003440100013310), (5, 0o343400040123000310410004230300034140),
       (6, 0o311440040324300140432001230410033430400342130),
       (6, 0o344340040332100340213003420410042130400314130),
       (5, 0o443300030244000320440004330200043320)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead54 <|
      CycleCode.dead_cons dead56 <|
      CycleCode.dead_cons dead57 <|
      CycleCode.dead_cons dead59 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
