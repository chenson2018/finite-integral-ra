/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part20
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part25
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part37
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part40

/-!
# The refutation of $739_{1316}$, part 41
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 41. -/
def lemmas41 : List CycleCode.ChunkLemma :=
  [⟨5, 0o214200020341000140310003340100021110, 0, 1, 4, 4, [0o00200231504, 0o10400251340,
    0o20200231540], [0, 1, 2]⟩,
   ⟨5, 0o314200040341000140310003340100021110, 0, 1, 4, 4, [0o30300305421, 0o40400254013], [0,
    1]⟩,
   ⟨5, 0o311400040341000140310001340100031110, 0, 1, 4, 4, [0o50300005341, 0o60300405132,
    0o70500512304, 0o100200401523], [0, 1, 2, 3]⟩,
   ⟨5, 0o313400040341000140310004340100031110, 0, 1, 4, 4, [0o110300015042, 0o120300405231,
    0o130400152340, 0o140200042531], [0, 1, 2, 3]⟩,
   ⟨5, 0o131400010432000430410001430100032110, 0, 1, 4, 4, [0o50300005241, 0o150400351042,
    0o160200312504, 0o170000034125], [0, 1, 0, 2, 3]⟩,
   ⟨5, 0o314300040132000110320003440400042230, 0, 1, 3, 4, [0o200400053210, 0o200400052310,
    0o210100234051, 0o220000024315], [0, 0, 1, 2, 3]⟩,
   ⟨5, 0o344400040311000340310003140400031130, 0, 1, 4, 4, [0o70300405132, 0o170400352014,
    0o130200140523, 0o230400053012], [0, 1, 2, 3, 3]⟩,
   ⟨5, 0o414400030433000130310003440400034130, 0, 1, 1, 4, [0o240400051240, 0o240100041052,
    0o250000403125, 0o260000014325, 0o270100310452], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o331100040331000440210001420200011120, 0, 1, 1, 4, [0o300000214305, 0o310000321405,
    0o320300015420, 0o330100013250], [0, 1, 2, 3, 2]⟩]

/-- The networks of the lemmas of part 41 are well formed and occur in no representation. -/
theorem dead41 : ∀ p ∈ lemmas41.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 2), (8, 1), (8, 3), (0, 3), (8, 4), (7, 0), (8, 6), (8, 5), (8, 7), (6, 0), (8, 9),
       (8, 8), (8, 10), (5, 18), (8, 12), (8, 11), (2, 0), (8, 13), (8, 14), (6, 1), (1, 0),
       (8, 16), (0, 16), (3, 4), (8, 25), (8, 24), (4, 0), (6, 5)])
    (imports :=
      [(6, 0o431110030421200430313001240320011140200124220),
       (6, 0o134110010423300430331003240210014420200141120),
       (6, 0o433110030432100430331004440230012420200111420),
       (6, 0o124340010421100230214003220140041110300313340),
       (6, 0o311340040334400140243001420110043310300334140), (4, 0o244000020440000330100003310),
       (6, 0o411310030411100130444001130340041340300113340),
       (6, 0o444340030431100330411003430140041110300311340),
       (6, 0o414130030141100110343003340440011330400414330),
       (5, 0o314400040341000140310003340100031110),
       (6, 0o411330030411100130444001130430041330400413430),
       (6, 0o343410040444300330411004330410033130400141130),
       (6, 0o314110040143300110343003340440014330400144330),
       (6, 0o432140030431200430113002410310011140300324140),
       (6, 0o344210040331100340314003440310021140300113140),
       (6, 0o231140020134400410133001410330013440300334440),
       (5, 0o414400030132000110320003440400032230),
       (6, 0o112330010423300130334002240330044440400443430),
       (6, 0o242330020113300310344002140330044340300443440),
       (5, 0o434400030113000410310003140400034130), (5, 0o444100030434000330110003410400013130),
       (6, 0o444120030431100330341003440430011330400211430),
       (6, 0o334110040344300440413003330410013130400144130),
       (6, 0o333440040433400430311004440310034140300331140),
       (6, 0o244120020142300310313003340130012110100244410),
       (6, 0o334130040241300420123003310130011210100444410),
       (5, 0o312200040341000140310002340100021110), (5, 0o423200030341000240310004340100021110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
