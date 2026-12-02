/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part30
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part37
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part45
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part47
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part48
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part49
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part50
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part51

/-!
# The refutation of $758_{1316}$, part 52
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 52. -/
def lemmas52 : List CycleCode.ChunkLemma :=
  [⟨7, 0o233342020221210420321204240234041220340321440302123340, 0, 1, 4, 2, [0o00000316027,
    0o10607032416], [0, 1, 1]⟩,
   ⟨7, 0o132443010244240420213202320211033120240324120404321330, 0, 1, 2, 1, [0o20500745061,
    0o30300427516, 0o40000026147], [0, 1, 2, 0]⟩,
   ⟨7, 0o122113010433420230442302430231014320140132410304241340, 0, 1, 2, 2, [0o50500741635,
    0o60500701524], [0, 1]⟩,
   ⟨7, 0o121223010334210240234301420342023440310223340304142140, 0, 1, 2, 2, [0o30501746032], [0,
    0]⟩,
   ⟨7, 0o414222030211210120224303120321021240430223230402141430, 0, 1, 2, 3, [0o70000136427], [0,
    0]⟩,
   ⟨7, 0o241241020241220320424301330221021220430323230401241430, 0, 1, 2, 3, [0o70000135247], [0,
    0]⟩,
   ⟨7, 0o343312040131320310142204410224041320320142240402223230, 0, 1, 4, 4, [0o41000036247,
    0o101200023764, 0o110100063574, 0o120000541267, 0o130300467215, 0o101200041726, 0o70000024317,
    0o140000623517], [0, 1, 2, 1, 3, 4, 5, 6, 7, 5, 6, 6]⟩,
   ⟨7, 0o442134030234410320224202420311013240230433120303121440, 0, 1, 2, 1, [0o151200064751,
    0o160405073461, 0o101200063751, 0o171000065417, 0o201500734561, 0o210000014067,
    0o220401076532, 0o51500740361, 0o230201506732, 0o150200014756], [0, 1, 2, 3, 4, 5, 6, 7, 0, 8,
    7, 9, 7]⟩,
   ⟨7, 0o144243010132240310422103430221022220120322210404311230, 0, 1, 1, 1, [0o41000050167,
    0o240000651407, 0o250000651407, 0o261200031765, 0o40000036107, 0o271000401567], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨7, 0o121422010214340220243401120234033320120244410302333240, 0, 1, 4, 2, [0o70000026347], [0,
    0]⟩,
   ⟨7, 0o243214020224210320423204230143023210340124340403124330, 0, 1, 2, 2, [0o70300047263],
    [0]⟩]

/-- The networks of the lemmas of part 52 are well formed and occur in no representation. -/
theorem dead52 : ∀ p ∈ lemmas52.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code)),
       lemmas50.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code))])
    (refs :=
      [(18, 6), (14, 1), (15, 3), (17, 2), (12, 0), (6, 1), (18, 5), (18, 4), (7, 0), (5, 0),
       (13, 4), (3, 20), (2, 59), (8, 0), (11, 3), (10, 0), (4, 63), (16, 0), (14, 2), (17, 3),
       (9, 0), (1, 36), (13, 5), (0, 33)])
    (imports :=
      [(6, 0o344230040334200340234003420340023440100423310),
       (7, 0o314221040332420140243403420234022320140234410301233340),
       (6, 0o332110040224300420412002230430013130400142430),
       (7, 0o232334020142340410232302320312042440210442120303342140),
       (5, 0o321400040431000230410001430100031110),
       (6, 0o124410010224300220143003210210033320400144130),
       (6, 0o221310020423400230312001240340044140300132340),
       (6, 0o223340020323400240121004210210044220300331140),
       (5, 0o213400020431000130410004430300031140), (5, 0o331400040431000430410001430100031110),
       (6, 0o131440010243200420413001330410034130100324110),
       (6, 0o324210040431300230143003410310021340400144130),
       (6, 0o333140040213400420421004130310014240300331140),
       (5, 0o313400040123000110310004240300034140),
       (7, 0o133234010212340420412104130221022120340442240303311340),
       (5, 0o334100040234000420340003440100013310),
       (7, 0o212143020333210140232102420243014420430322330404114430),
       (5, 0o334100040231000420320003440100011210),
       (7, 0o314312040231140120223403420421041230340114240302331340),
       (7, 0o334112040133340410321403440221014220340141240302331340),
       (6, 0o144320010214300320241003120130043310100241410),
       (6, 0o144330010214300320241003120130043310100441410),
       (6, 0o141340010234300320142001410420043330100342210),
       (6, 0o121430010443100230241001320130034310300411440)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_cons dead50 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
