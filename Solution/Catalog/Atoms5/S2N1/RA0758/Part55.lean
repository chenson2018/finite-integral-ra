/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part35
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part46
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part47
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part48
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part49
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part51
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part52
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part53

/-!
# The refutation of $758_{1316}$, part 55
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 55. -/
def lemmas55 : List CycleCode.ChunkLemma :=
  [⟨7, 0o232423020232110420134202410413032430340213140304124340, 0, 1, 2, 2, [0o01200640712,
    0o10000604127, 0o21000013247, 0o30100012374], [0, 1, 2, 2, 2, 3]⟩,
   ⟨7, 0o221321020333120240213401420234044120220214420301233240, 0, 1, 4, 2, [0o41100654073,
    0o50300037106, 0o60004216507], [0, 1, 2]⟩,
   ⟨7, 0o312312040122120110233402220334042440210114420302233140, 0, 1, 2, 4, [0o40100523174,
    0o71500705426, 0o100206130742, 0o110300027146, 0o120000041627, 0o131200065741], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨7, 0o333212040221340420142104210234021320210142420302313140, 0, 1, 2, 4, [0o140400075316,
    0o150500753601], [0, 1]⟩,
   ⟨7, 0o113212010122120110323404240421022230340114240302231340, 0, 1, 2, 4, [0o40100532174,
    0o100206120743, 0o110300037146, 0o120000041637, 0o50400074215], [0, 0, 1, 2, 3, 4]⟩,
   ⟨7, 0o321444040423330230244401220211034320220343120303431240, 0, 1, 1, 2, [0o121200040725,
    0o161300127065, 0o121200060725, 0o10000246157, 0o120200050724, 0o120200006745,
    0o140000006457], [0, 0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨7, 0o213311020232240120143104410224042320120124210401313230, 0, 1, 2, 2, [0o170500765134,
    0o200500765134, 0o210400671543, 0o220200421730], [0, 1, 2, 0, 1, 3, 3, 3]⟩,
   ⟨7, 0o342443040314130340213102120212033120240314120404412330, 0, 1, 2, 2, [0o230500701254,
    0o240400073125], [0, 1]⟩,
   ⟨7, 0o213321020221420120422304230314041240130232110301243440, 0, 1, 2, 2, [0o250200105723,
    0o260500765410, 0o01300207143], [0, 1, 2]⟩,
   ⟨7, 0o324224040411130230214103120312021140340213140403412330, 0, 1, 2, 2, [0o270200014752,
    0o301200421765], [0, 1]⟩,
   ⟨7, 0o212313020213220120214302120243044120220123320404244230, 0, 1, 2, 3, [0o310607045613,
    0o01300407631, 0o140300047016, 0o250200602741], [0, 1, 2, 3, 2]⟩,
   ⟨7, 0o434221030421320430124303210313021240120243110401244230, 0, 1, 3, 2, [0o321200061743,
    0o331500761403, 0o111100054076, 0o341500761403, 0o351102105473, 0o271000004567,
    0o361400071403], [0, 1, 2, 3, 1, 4, 4, 4, 5, 3, 0, 2, 3, 6, 6, 6]⟩,
   ⟨7, 0o322312040221240220423402230341041240310124340402331130, 0, 1, 2, 2, [0o260300407362,
    0o250200015723], [0, 1]⟩]

/-- The networks of the lemmas of part 55 are well formed and occur in no representation. -/
theorem dead55 : ∀ p ∈ lemmas55.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code))])
    (refs :=
      [(16, 2), (16, 3), (6, 0), (4, 1), (14, 5), (13, 0), (15, 1), (7, 16), (15, 2), (6, 1),
       (5, 0), (10, 0), (8, 0), (16, 4), (0, 114), (1, 15), (1, 31), (1, 14), (16, 7), (16, 9),
       (14, 4), (12, 3), (16, 5), (9, 0), (15, 8), (11, 3), (1, 36), (2, 20), (3, 2), (15, 3),
       (4, 0)])
    (imports :=
      [(6, 0o441230030233400320234001420210024420300433140),
       (6, 0o332430040243200420434002330420034430100423210),
       (5, 0o134200010314000440310003140100023110), (5, 0o412300030314000140310002140300043140),
       (6, 0o221310020423400230312001240340044140300132340),
       (5, 0o334100040231000420320003440100011210),
       (7, 0o132443010244240420213202320211033120240324120404321330),
       (6, 0o234340020241200420123003310410041230300324140),
       (7, 0o122113010433420230442302430231014320140132410304241340),
       (5, 0o324400040413000230410003130100034110), (5, 0o313400040123000110310004240300034140),
       (5, 0o431100030111000410430001130400011430), (5, 0o334100040234000420340003440100013310),
       (6, 0o334240040244300420443003330210023320400344130),
       (6, 0o224430020424300230143003210430033330400444430),
       (6, 0o412140030213100120232002120240014420100312310),
       (6, 0o312140040213100120232002120240014420100312310),
       (6, 0o212130020214100120242002120230013320100412410),
       (6, 0o433110030142200410224004320320012240400123230),
       (6, 0o221440020334100240214001420310033140300313140),
       (6, 0o223340020323400240121004210210044220300331140),
       (6, 0o332110040224300420412002230430013130400142430),
       (6, 0o414220030212100120242003120230022320300212440),
       (5, 0o321400040431000230410001430100031110),
       (7, 0o144243010132240310422103430221022220120322210404311230),
       (7, 0o213134020424340130214204220221013120120443210303321240),
       (6, 0o144330010214300320241003120130043310100441410),
       (6, 0o421330030241300220431001330410041430300441140),
       (6, 0o321330040241300220431001330410041430300441140),
       (7, 0o121223010334210240234301420342023440310223340304142140),
       (5, 0o213400020431000130410004430300031140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
