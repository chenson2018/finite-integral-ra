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
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part48
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part53
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part55
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part56
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part57

/-!
# The refutation of $758_{1316}$, part 58
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 58. -/
def lemmas58 : List CycleCode.ChunkLemma :=
  [⟨7, 0o412312030414230130321402140221043220340121240302431340, 0, 1, 2, 4, [0o00300207165,
    0o10400070543, 0o10200024756, 0o20100301572, 0o30300027051], [0, 1, 1, 2, 3, 4, 4, 4]⟩,
   ⟨7, 0o314421040313420140423103130212034220340234140301212340, 0, 1, 4, 2, [0o11400071543,
    0o11200024756, 0o21100310572, 0o30100025071], [0, 0, 0, 1, 2, 2, 3, 3]⟩,
   ⟨7, 0o413144030142120110231204320341012440310311340303221140, 0, 1, 2, 2, [0o40400074632,
    0o51200561732, 0o61400072164], [0, 1, 2]⟩,
   ⟨7, 0o144322010332420340443103430112042310440234130302212340, 0, 1, 4, 2, [0o60100062074,
    0o70000036427, 0o10200025746, 0o11300017342, 0o100400672143, 0o110000146027, 0o120000456107,
    0o131400071243, 0o60100024576, 0o140100041372], [0, 1, 0, 2, 3, 4, 5, 6, 7, 7, 7, 8, 7, 9, 9,
    9, 9]⟩,
   ⟨7, 0o422134030323420240123402210224014220320434240103233210, 0, 1, 2, 2, [0o150607046315],
    [0]⟩,
   ⟨7, 0o431231030412140430212201120234022120220412420301323240, 0, 1, 2, 4, [0o140100010673,
    0o161300037015, 0o171000054167], [0, 1, 1, 2]⟩,
   ⟨7, 0o213242020433440130441204430241024320130331310302321440, 0, 1, 2, 2, [0o200607602451],
    [0]⟩,
   ⟨7, 0o241241020241420320234101320223021420420333230101214210, 0, 1, 3, 3, [0o11100031670,
    0o211100123076, 0o220000526317, 0o230000235417], [0, 0, 1, 2, 3, 3, 2]⟩]

/-- The networks of the lemmas of part 58 are well formed and occur in no representation. -/
theorem dead58 : ∀ p ∈ lemmas58.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas55.map (fun l => (l.n, l.code)),
       lemmas56.map (fun l => (l.n, l.code)),
       lemmas57.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 4), (4, 0), (11, 2), (12, 0), (5, 0), (11, 7), (6, 1), (2, 0), (11, 18), (11, 19),
       (9, 7), (1, 39), (12, 1), (10, 1), (7, 0), (11, 23), (10, 12), (0, 47), (3, 1), (11, 26)])
    (imports :=
      [(6, 0o413430030242400120432004330120032410400432230),
       (5, 0o213400020431000130410004430300031140),
       (6, 0o121320010442300230234001320340042440100243310),
       (5, 0o443300030244000320440004330200043320), (5, 0o313400040123000110310004240300034140),
       (6, 0o414320030324100140243003220430043330400214430),
       (5, 0o324400040413000230410003130100034110), (5, 0o331400040431000430410001430100031110),
       (6, 0o132440010321200440431002230410031430400321130),
       (6, 0o423320030314100240234004120340043440400213330),
       (6, 0o433110030142200410224004320320012240400123230),
       (6, 0o334120040241400420431003330410011430300231140),
       (5, 0o343400040123000310410004230300034140),
       (7, 0o221321020333120240213401420234044120220214420301233240),
       (5, 0o334100040234000420340003440100013310),
       (6, 0o423120030314100240234004120340013440400213330),
       (7, 0o322312040221240220423402230341041240310124340402331130),
       (6, 0o421340030221200220431001230410041430400321130),
       (6, 0o124410010224300220143003210210033320400144130),
       (6, 0o214430020322100140243003220430032330400414430)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead55 <|
      CycleCode.dead_cons dead56 <|
      CycleCode.dead_cons dead57 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
