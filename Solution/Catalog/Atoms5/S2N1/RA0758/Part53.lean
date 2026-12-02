/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part32
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part35
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part45
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part46
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part47
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part48
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part51
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part52

/-!
# The refutation of $758_{1316}$, part 53
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 53. -/
def lemmas53 : List CycleCode.ChunkLemma :=
  [⟨6, 0o111310010412300130324001140240042220100143310, 0, 1, 4, 4, [0o00500651043,
    0o10400065043, 0o20400065403, 0o30200341605, 0o40500614305, 0o50500614305, 0o60300016305,
    0o70500614305, 0o100100031560, 0o110400060435, 0o60300016205, 0o100100021560, 0o60400060435,
    0o120400261405, 0o130100034560], [0, 1, 2, 3, 4, 5, 6, 7, 8, 6, 9, 8, 10, 1, 11, 12, 11, 10,
    4, 11, 6, 13, 8, 14, 8, 6, 9, 8]⟩,
   ⟨6, 0o413340030214100120242004120230043320300312440, 0, 1, 2, 2, [0o140000004526,
    0o150300126305, 0o161100005462], [0, 1, 2]⟩,
   ⟨6, 0o441230030233400320234001420210024420300433140, 0, 1, 2, 4, [0o171300216540,
    0o100400060542, 0o200100045163], [0, 1, 2]⟩,
   ⟨6, 0o332430040243200420434002330420034430100423210, 0, 1, 2, 2, [0o210505603412,
    0o220606234015], [0, 1]⟩,
   ⟨6, 0o334240040244300420443003330210023320400344130, 0, 1, 2, 3, [0o230200150623,
    0o200000405136, 0o230200150624, 0o200000305146, 0o200500614302], [0, 1, 2, 3, 4, 4]⟩,
   ⟨6, 0o414220030212100120242003120230022320300212440, 0, 1, 3, 3, [0o240102354061,
    0o250005432016, 0o150000125306], [0, 1, 2, 2]⟩,
   ⟨6, 0o441310030244300320242001320210043320300142140, 0, 1, 2, 2, [0o260500642315,
    0o270200532641], [0, 1]⟩,
   ⟨6, 0o433110030142200410224004320320012240400123230, 0, 1, 4, 4, [0o130000001536,
    0o300000014256, 0o101200023654, 0o160300006521, 0o101200041625, 0o150000024316], [0, 1, 2, 0,
    3, 4, 5, 5, 5]⟩,
   ⟨6, 0o343110040113400310342004140310014340100132110, 0, 1, 2, 2, [0o310000312456,
    0o320500653412, 0o160400065413, 0o130300026413, 0o330300326451], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o221440020334100240214001420310033140300313140, 0, 1, 2, 2, [0o340001025436], [0]⟩,
   ⟨6, 0o341230040334100340214001420310023140300413140, 0, 1, 2, 2, [0o350403462150], [0]⟩,
   ⟨6, 0o431210030422300430314001240430022130300143440, 0, 1, 2, 2, [0o360500620534,
    0o370200520634, 0o400400362540], [0, 1, 2]⟩,
   ⟨6, 0o342210040441300330234002320340021440300143340, 0, 1, 2, 2, [0o410501620543], [0]⟩]

/-- The networks of the lemmas of part 53 are well formed and occur in no representation. -/
theorem dead53 : ∀ p ∈ lemmas53.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code))])
    (refs :=
      [(16, 0), (13, 0), (13, 1), (16, 1), (16, 2), (16, 3), (11, 0), (2, 19), (5, 0), (11, 1),
       (7, 5), (6, 0), (8, 0), (16, 4), (5, 1), (16, 5), (16, 6), (17, 0), (14, 1), (4, 17),
       (3, 60), (17, 4), (17, 5), (15, 4), (0, 30), (16, 8), (1, 21), (12, 6), (17, 6), (17, 7),
       (10, 14), (16, 9), (9, 16), (17, 10)])
    (imports :=
      [(6, 0o143110010311100340122004110430011230400112430),
       (5, 0o431100030111000410430001130400011430), (5, 0o313100040111000110340004140300011340),
       (6, 0o321410040233100220314001440310034140100113110),
       (6, 0o441340030221400320431001230410041430100331110),
       (6, 0o441330030221400320431001230410041430100431110),
       (5, 0o321400040431000230410001430100031110),
       (6, 0o414340030221400120431003230410041430100331110),
       (5, 0o213400020431000130410004430300031140), (5, 0o344400040431000330410003430100031110),
       (6, 0o321410040413400230214001120310034140100133110),
       (5, 0o313400040123000110310004240300034140), (5, 0o134200010314000440310003140100023110),
       (6, 0o223340020323400240121004210210044220300331140),
       (5, 0o412300030314000140310002140300043140),
       (6, 0o221310020423400230312001240340044140300132340),
       (6, 0o344230040334200340234003420340023440100423310),
       (7, 0o233342020221210420321204240234041220340321440302123340),
       (7, 0o314221040332420140243403420234022320140234410301233340),
       (6, 0o244230020414300330214003120310023140300443140),
       (7, 0o231312020122340410421201230112042210340141140302322340),
       (7, 0o414222030211210120224303120321021240430223230402141430),
       (7, 0o241241020241220320424301330221021220430323230401241430),
       (6, 0o413430030242400120432004330120032410400432230),
       (6, 0o322140040241300220431002330410011430300341140),
       (6, 0o431310030441200430143001310410041330300124140),
       (6, 0o311240040431300130143001410310021340400344130),
       (6, 0o341340040314300340242001120430043330100342410),
       (7, 0o343312040131320310142204410224041320320142240402223230),
       (7, 0o442134030234410320224202420311013240230433120303121440),
       (6, 0o124340010314200240134003110340043440300323340),
       (6, 0o114340010314200140234003120340043440300323340),
       (6, 0o234340020241200420123003310410041230300324140),
       (7, 0o243214020224210320423204230143023210340124340403124330)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
