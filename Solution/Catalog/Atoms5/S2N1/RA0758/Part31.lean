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
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part25
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part27
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part29
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part30

/-!
# The refutation of $758_{1316}$, part 31
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 31. -/
def lemmas31 : List CycleCode.ChunkLemma :=
  [⟨7, 0o111441010311240140421301130321031240220321220401341230, 0, 1, 2, 3, [0o01400070543,
    0o01100031674, 0o11100050674, 0o20500715046, 0o31400570164, 0o40300257346, 0o51400570164,
    0o61500705614, 0o70300457361, 0o100400170456, 0o111400570164, 0o121400270546], [0, 0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 10, 3, 4, 11, 6]⟩,
   ⟨7, 0o443143030413130330412404130232014120210312420404432130, 0, 1, 1, 1, [0o130000050617,
    0o10200001746, 0o140100016274, 0o01300037561, 0o11200010736, 0o151200123765, 0o00300047250,
    0o160100016274, 0o170500731265, 0o200000652107, 0o130400076402, 0o211100041276, 0o00200003745,
    0o131400074602, 0o10200060731, 0o221500734052, 0o230303217640, 0o241100041276], [0, 1, 2, 0,
    3, 4, 5, 0, 6, 4, 7, 5, 4, 7, 8, 0, 7, 9, 1, 2, 10, 1, 2, 10, 0, 2, 10, 0, 1, 11, 0, 3, 12,
    12, 13, 12, 14, 15, 13, 15, 0, 13, 16, 1, 11, 17, 1, 11, 17, 0, 11, 17]⟩,
   ⟨7, 0o123234010312230240311204140221022120120421210303421240, 0, 1, 1, 1, [0o251000351067,
    0o260000301567, 0o250000531607, 0o271000651307, 0o300100132570, 0o311000651307], [0, 1, 0, 2,
    3, 4, 4, 2, 3, 5]⟩]

/-- The networks of the lemmas of part 31 are well formed and occur in no representation. -/
theorem dead31 : ∀ p ∈ lemmas31.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 0), (10, 0), (0, 110), (0, 116), (3, 49), (0, 117), (6, 2), (12, 1), (4, 1), (0, 115),
       (3, 10), (7, 0), (4, 4), (0, 54), (4, 3), (5, 43), (0, 109), (3, 29), (9, 5), (11, 1),
       (3, 13), (0, 11), (1, 33), (13, 0), (2, 14), (2, 36)])
    (imports :=
      [(5, 0o213400020431000130410004430300031140), (5, 0o313400040123000110310004240300034140),
       (6, 0o322140040241300220431002330410011430100341110),
       (6, 0o232140020244100420413002330410013130100314110),
       (6, 0o144230010413100330214003120310024140100413110),
       (6, 0o332140040244100420413002330410013130100314110),
       (6, 0o223420020414300230124004110310033240100243110),
       (7, 0o432113030424110430211202220233013120120111410404124230),
       (6, 0o441230030211400320431001130410021430100431110),
       (6, 0o132140010244100420413002330410013130100314110),
       (6, 0o321240040241300220431001330410021430100341110),
       (5, 0o331400040431000430410001430100031110),
       (6, 0o341130040321200340134001210310011440300423140),
       (6, 0o231410020241300420431001330410031430300141140),
       (6, 0o341130040321200340134001210310011440400423130),
       (7, 0o123144010414340230324104140231013220140343410403311330),
       (6, 0o414340030313400140213003120410044130100334110),
       (6, 0o441130030213400320214001120310014140300433140),
       (6, 0o431340030421200430341001240310041340400321130),
       (7, 0o234432020241110420132403310341031440430412330402131430),
       (6, 0o441130030213400320214001120310014140400433130),
       (6, 0o121340010241400220431001330410041430100331110),
       (6, 0o121430010443100230241001320130034310300411440),
       (6, 0o144320010214300320241003120130043310100241410),
       (6, 0o212130020214100120242002120230013320100412410),
       (6, 0o144330010214300320241003120130043310100441410)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
