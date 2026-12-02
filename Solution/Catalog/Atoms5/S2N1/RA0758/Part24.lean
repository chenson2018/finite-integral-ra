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
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part12
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part20
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part21
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part22
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23

/-!
# The refutation of $758_{1316}$, part 24
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 24. -/
def lemmas24 : List CycleCode.ChunkLemma :=
  [⟨7, 0o314223040431120130124303410314021240130213110304243440, 0, 1, 2, 2, [0o00400072453,
    0o10200506734, 0o20101602573, 0o30500762403, 0o40400076354], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o412342030314210140414302130341043140310323340302141140, 0, 1, 2, 2, [0o21100613572,
    0o51000126437, 0o61500732654, 0o11200516724], [0, 1, 2, 3]⟩,
   ⟨7, 0o134143010313240440421303130221014220430321230404341430, 0, 1, 2, 3, [0o71400070543,
    0o101000054617, 0o110400073256, 0o121200032756], [0, 0, 1, 2, 3]⟩,
   ⟨7, 0o314414040131130110241103420222031320340111240303412340, 0, 1, 2, 4, [0o130500761205,
    0o140300507361, 0o150400376054, 0o160504735206, 0o170400473056, 0o201000123657,
    0o211300067215, 0o220203610752, 0o100200035726, 0o230200350761], [0, 1, 2, 3, 4, 0, 5, 6, 7,
    8, 9, 5, 6, 7, 8, 9]⟩,
   ⟨7, 0o212421020411320130214302120412031130120243110401242230, 0, 1, 3, 2, [0o240200163724,
    0o150400071542, 0o250400270541, 0o260500761542, 0o30100150274, 0o270205601724], [0, 1, 1, 1,
    2, 2, 3, 4, 5, 1, 1, 2, 2]⟩,
   ⟨7, 0o312433040421210130321402240413031230410421130304134140, 0, 1, 2, 2, [0o101000045627,
    0o01500712406], [0, 1]⟩]

/-- The networks of the lemmas of part 24 are well formed and occur in no representation. -/
theorem dead24 : ∀ p ∈ lemmas24.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 17), (2, 48), (10, 2), (11, 2), (3, 50), (9, 2), (1, 0), (12, 0), (12, 1), (0, 97),
       (2, 33), (2, 54), (11, 6), (6, 4), (7, 4), (3, 15), (0, 4), (8, 0), (4, 23), (2, 49),
       (2, 14), (3, 53), (2, 34), (4, 52)])
    (imports :=
      [(6, 0o244230020414300330214003120310023140300443140),
       (6, 0o243340020423400330341004240310044340100331110),
       (7, 0o231121020323140440422301230134014210430212430301343440),
       (6, 0o441230030213400320234001120310024440300433140),
       (6, 0o243240020433200330431004430410024430400321130),
       (6, 0o344420040313400340123003110310034240300234140),
       (6, 0o431410030421400430341001240310031340400131130),
       (5, 0o213400020431000130410004430300031140), (5, 0o412300030314000140310002140300043140),
       (6, 0o214340020313400140213003120410044130100334110),
       (6, 0o132430010221400420431002230410031430100431110),
       (6, 0o341240040144300310431001330410023430400341130),
       (6, 0o313410040223400120414004230320034140100133210),
       (6, 0o332420040221400420431002230410031430100231110),
       (7, 0o321411040411230230422301130134031210430122430301443440),
       (6, 0o321110040424100230243001220430013330400114430),
       (6, 0o321140040241300220431001330410011430100341110),
       (5, 0o331400040431000430410001430100031110),
       (7, 0o322142040141340210331402340243011420230341320102334410),
       (6, 0o421320030334100240234001420340043440100213310),
       (6, 0o212130020214100120242002120230013320100412410),
       (6, 0o321110040441200230243001320430011330400124430),
       (6, 0o124340010221400220431003230410041430100331110),
       (7, 0o223114020123410210332404240213014420410132130103134110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
