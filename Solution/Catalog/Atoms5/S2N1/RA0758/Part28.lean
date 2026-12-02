/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part22
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part25
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part27

/-!
# The refutation of $758_{1316}$, part 28
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 28. -/
def lemmas28 : List CycleCode.ChunkLemma :=
  [⟨6, 0o412230030413100130341002140310024340300411140, 0, 1, 2, 2, [0o01300426053,
    0o10200431650], [0, 1]⟩,
   ⟨6, 0o342320040312400340341002140310042340400231130, 0, 1, 2, 2, [0o21200052634,
    0o31404162053, 0o11200321640], [0, 1, 2, 2]⟩,
   ⟨6, 0o413420030411300130124004110310031240100243110, 0, 1, 2, 2, [0o40400165432,
    0o51400462315, 0o60500650432, 0o71200540623, 0o100200045623, 0o110100040263], [0, 1, 2, 3, 4,
    5, 5]⟩,
   ⟨6, 0o113440010414100130213004120430033130400314430, 0, 1, 3, 2, [0o121200201634,
    0o131500603214, 0o141500630254, 0o20200023605, 0o151500630254, 0o161500630254, 0o171500632054,
    0o111300026410, 0o201500602345, 0o111100025460, 0o210300306124], [0, 0, 1, 2, 1, 3, 4, 3, 5,
    6, 7, 7, 8, 9, 10]⟩,
   ⟨6, 0o311240040341100140431001330410021430400311130, 0, 1, 2, 2, [0o220500625430,
    0o230200315620, 0o241400265430], [0, 1, 2, 1]⟩,
   ⟨6, 0o232440020244200420413002330410033130100324110, 0, 1, 2, 2, [0o250500623051,
    0o260102504163], [0, 1]⟩,
   ⟨6, 0o341230040134200310214001420310023140100423110, 0, 1, 2, 2, [0o270400460153,
    0o271400561042], [0, 1]⟩]

/-- The networks of the lemmas of part 28 are well formed and occur in no representation. -/
theorem dead28 : ∀ p ∈ lemmas28.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 51), (8, 1), (7, 0), (10, 0), (2, 48), (8, 3), (0, 110), (0, 112), (4, 0), (9, 0),
       (0, 55), (0, 56), (0, 48), (0, 124), (0, 21), (0, 125), (0, 32), (8, 4), (8, 6), (6, 6),
       (3, 19), (0, 82), (10, 2), (5, 1)])
    (imports :=
      [(6, 0o141430010412300330214001120310032140100443110),
       (6, 0o433310030441100430223004320420041230300114240),
       (5, 0o213400020431000130410004430300031140),
       (7, 0o211334020233340120323401440123044210210444220303334140),
       (6, 0o231240020143200410413001330410024130100324110),
       (6, 0o213140020312100140143004110210012320400314130),
       (6, 0o322140040241300220431002330410011430100341110),
       (6, 0o321410040441300230214001320310031140100143110),
       (5, 0o331400040431000430410001430100031110), (5, 0o313400040123000110310004240300034140),
       (6, 0o431210030443100430214001320310024140400113130),
       (6, 0o331240040334100440214001420310023140400313130),
       (6, 0o331240040421400430341001240310021340100331110),
       (6, 0o431410030421400430341001240310031340100131110),
       (6, 0o431240030421400430341001240310021340100331110),
       (6, 0o413440030241400120431004330410031430100331110),
       (6, 0o344410040331400340213003420410031130100134110),
       (6, 0o341230040334100340233001420330023440100414410),
       (6, 0o314420040133100110314003440310034140100213110),
       (6, 0o313410040223400120414004230320034140100133210),
       (6, 0o314410040143200110413003330410034130100124110),
       (6, 0o222120020312400240341002140310012340400231130),
       (7, 0o213443020424430130212404220412033130210332120404432130),
       (6, 0o124410010224300220143003210210033320400144130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
