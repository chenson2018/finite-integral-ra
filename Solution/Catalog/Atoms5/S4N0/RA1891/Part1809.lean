/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part103
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part322
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part330
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part366
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part525
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part580
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part593
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part628
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part646
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part651
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part785
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part832
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part987
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1036
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1038
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1112
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1144
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1154
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1169
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1206
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1208
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1236
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1259
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1349
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1475
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1479
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1573
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1670
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1688
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1747
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1775
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1807
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1809
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1809. -/
def lemmas1809 : List CycleCode.ChunkLemma :=
  [⟨8, 0o133123310133414310421223340134413210434241340313124330134244110, 0, 1, 3, 4,
    [0x00400387410, 0x10200473810], [0, 1, 1, 0, 0, 1, 1, 1, 1]⟩,
   ⟨8, 0o313143230343142130443323440311213430141413110423431440222221220, 0, 1, 4, 4,
    [0x20064135708, 0x01300538741, 0x31784351076, 0x41214375860, 0x51253102847], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o334134130142433310331344430131412310423341340414331240113443110, 0, 1, 2, 4,
    [0x01300628541, 0x60432187056], [0, 1]⟩,
   ⟨8, 0o141433410243134420434311440134343310143314310443334440144133410, 0, 1, 3, 3,
    [0x00300638210, 0x11500823610], [0, 1, 1]⟩,
   ⟨8, 0o411131340441343140343241430343111430143333410341423430133413410, 0, 1, 3, 3,
    [0x70786320451, 0x81457683410, 0x90526834051, 0xa0440683251, 0xb0340638215, 0x00100071482,
    0xc0524863015, 0xd1783264051, 0xe0783264015], [0, 0, 1, 2, 2, 3, 4, 5, 6, 6, 5, 7, 8]⟩,
   ⟨8, 0o112311310413431140133442110122333310144143210431342440131434310, 0, 1, 4, 3,
    [0xf0425384610, 0x00100167083], [0, 1]⟩,
   ⟨8, 0o134433110143242310444134440113443410333324130443413340112343410, 0, 1, 3, 2,
    [0x00300238470], [0]⟩,
   ⟨8, 0o314443330313144130143444110324143430133413210433444340134413310, 0, 1, 4, 3,
    [0x00500823610, 0x100415380726, 0x10300638210, 0x110020354178], [0, 1, 2, 3]⟩,
   ⟨8, 0o344413130311443430131344110234341320343141330143434410313433430, 0, 1, 4, 4,
    [0x120227054816, 0x00500846570, 0x131780726351], [0, 1, 2]⟩,
   ⟨8, 0o144122310114341410334144130442314340123234410432412240131433310, 0, 1, 4, 4,
    [0x140207614832, 0x150304718623, 0x161628016534, 0x01100051682, 0x170547860123], [0, 1, 2, 2,
    0, 1, 3, 3, 4, 4]⟩,
   ⟨8, 0o341324330314334430334141130414334340131234110234314320334431330, 0, 1, 4, 4,
    [0x00500847630, 0x180270153864, 0x190340718536, 0x1a1265403817, 0x1b0556803417,
    0x1c0001364758, 0x1d1571853024, 0x1e0440583671, 0x1f1470683415, 0x200151607483,
    0x211243502817], [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 0, 2, 10, 5]⟩,
   ⟨8, 0o334414430114344310414344140211244120433134140334431330144423310, 0, 1, 3, 4,
    [0x01500856310, 0x221217420865, 0x11300368510, 0x231334628710], [0, 1, 2, 3]⟩,
   ⟨8, 0o131442310442143340344211430432442440123414310132422210133143310, 0, 1, 4, 4,
    [0x240174230185, 0x01300648750, 0x250120635184, 0x261143271085], [0, 0, 1, 2, 3]⟩,
   ⟨8, 0o142334210334144430134142310314134330133314110324414330124413210, 0, 1, 3, 4,
    [0x270556872310, 0x281012506378, 0x290025610378, 0x2a0668752310, 0x2b0365378210,
    0x2c0573825610, 0x01100501486, 0x2d0121065387], [0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 6, 7]⟩]

/-- The networks of the lemmas of part 1809 are well formed and occur in no representation. -/
theorem dead1809 : ∀ p ∈ lemmas1809.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas103.map (fun l => (l.n, l.code)),
       lemmas322.map (fun l => (l.n, l.code)),
       lemmas330.map (fun l => (l.n, l.code)),
       lemmas366.map (fun l => (l.n, l.code)),
       lemmas458.map (fun l => (l.n, l.code)),
       lemmas525.map (fun l => (l.n, l.code)),
       lemmas580.map (fun l => (l.n, l.code)),
       lemmas593.map (fun l => (l.n, l.code)),
       lemmas628.map (fun l => (l.n, l.code)),
       lemmas646.map (fun l => (l.n, l.code)),
       lemmas651.map (fun l => (l.n, l.code)),
       lemmas785.map (fun l => (l.n, l.code)),
       lemmas832.map (fun l => (l.n, l.code)),
       lemmas987.map (fun l => (l.n, l.code)),
       lemmas1036.map (fun l => (l.n, l.code)),
       lemmas1038.map (fun l => (l.n, l.code)),
       lemmas1112.map (fun l => (l.n, l.code)),
       lemmas1144.map (fun l => (l.n, l.code)),
       lemmas1154.map (fun l => (l.n, l.code)),
       lemmas1169.map (fun l => (l.n, l.code)),
       lemmas1206.map (fun l => (l.n, l.code)),
       lemmas1208.map (fun l => (l.n, l.code)),
       lemmas1236.map (fun l => (l.n, l.code)),
       lemmas1259.map (fun l => (l.n, l.code)),
       lemmas1349.map (fun l => (l.n, l.code)),
       lemmas1424.map (fun l => (l.n, l.code)),
       lemmas1475.map (fun l => (l.n, l.code)),
       lemmas1479.map (fun l => (l.n, l.code)),
       lemmas1573.map (fun l => (l.n, l.code)),
       lemmas1670.map (fun l => (l.n, l.code)),
       lemmas1688.map (fun l => (l.n, l.code)),
       lemmas1747.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1775.map (fun l => (l.n, l.code)),
       lemmas1807.map (fun l => (l.n, l.code))])
    (refs :=
      [(34, 0), (32, 3), (19, 22), (33, 30), (19, 24), (30, 31), (6, 21), (2, 15), (7, 16),
       (2, 16), (2, 17), (2, 18), (2, 19), (2, 20), (2, 21), (8, 27), (14, 13), (0, 10), (28, 3),
       (13, 30), (12, 16), (12, 17), (22, 29), (12, 19), (1, 13), (15, 30), (17, 28), (15, 11),
       (1, 12), (21, 15), (18, 22), (24, 19), (3, 5), (11, 17), (29, 5), (20, 30), (23, 2),
       (9, 16), (10, 29), (5, 4), (27, 28), (16, 9), (4, 20), (26, 1), (25, 17), (31, 19)])
    (imports :=
      [(6, 0o311340030114300110333001130440034340100433410),
       (6, 0o311440030113300110434001140430043340100434310),
       (8, 0o443332140134321410433243340411134340121333110242221220411411440),
       (8, 0o121333110431243240331141330421431340243321220223411420413443240),
       (8, 0o134433210443132340134414410134243310142314310133344410222122320),
       (8, 0o342413130311441430233142120232241320213143320333412130411423340),
       (8, 0o421133240433114240441331340221313420133311210433131340124333310),
       (8, 0o141311310133444410133441310443333340141143410331443430234431320),
       (8, 0o131342310321114330313341230314431130434413140412134340134444110),
       (8, 0o311443330114344110413331140334444130133433310413434340234343120),
       (8, 0o141343310333441430413441340413333140144443110333443430231434320),
       (8, 0o143443310333414430113443310414443140131443110333144330234441320),
       (8, 0o413143340443133140143333410134413410344413330143334410233344420),
       (8, 0o331141430114433310433441140343314330144443410311343430243434120),
       (8, 0o441133340113344410344331130434413440133334310143434310234343420),
       (8, 0o313244330311444130113443110313421130123443110314443230134443110),
       (8, 0o433134440414133340134133110443314340334314430434313340143334310),
       (8, 0o313244430341134130433443440141321310444413440334341430144434310),
       (8, 0o141321410144133410434331440113334310341214130411333440443331140),
       (8, 0o332141330134434310143342310341114430143443410431331440434413340),
       (8, 0o311343330124112110412431240242434120144412410413142440132344110),
       (8, 0o331413330421144340241211220444241440214111420343424130134124410),
       (8, 0o143431310334131430113443310312244130131313110441342340331421430),
       (8, 0o411324440113221110244341120143433410133224410424233340141443210),
       (8, 0o344313130341443430134344410313331330344144130333433430113434310),
       (8, 0o314334130334414130414334340413334140233344120334133330414333340),
       (8, 0o413314440434113140434313340134434310344114330314134430343144130),
       (8, 0o314331430144133110443434440133334410433313340411343340443333140),
       (8, 0o314334430334414130443344340133334410133343310414133340144433110),
       (8, 0o313442130314423130113343110433444140113443310442233140113443410),
       (8, 0o333411430441433340133413410131441310433143340331341330443143340),
       (8, 0o441413340331443430131441310143241310344141430343443430133424410),
       (8, 0o134432310334443330431344340334144330113341310342434130133413410),
       (8, 0o344143130411344440331134130434411340322431330313414230314342130),
       (8, 0o314133430313144130121134110434313240433311340443414340144333410),
       (8, 0o233134420114312310444333140314414430134334110334134330142344310),
       (8, 0o144324310344213430131344410321434330141221210424131440133441210),
       (8, 0o311413330331144130244341320421441440243114220423431440134443210),
       (8, 0o341232430132413410314431330243422120132344410312143330143342110),
       (8, 0o344431430111444410231434120334241330132341310331444330144322310),
       (8, 0o411343340321144130344331230342431430314414430413432140134344110),
       (8, 0o413213340314344130444133140134424410323134330313414230234343120),
       (8, 0o113144410213143120433423140431413340132413310334441330143242310),
       (8, 0o341314430341414430311331430134231110343141330324134430144323210),
       (8, 0o323414230113433210313433130413243140314143130444343140123324410),
       (8, 0o321413330141344210443321440343141430344133430433433440134214310)])
    (CycleCode.dead_cons dead103 <|
      CycleCode.dead_cons dead322 <|
      CycleCode.dead_cons dead330 <|
      CycleCode.dead_cons dead366 <|
      CycleCode.dead_cons dead458 <|
      CycleCode.dead_cons dead525 <|
      CycleCode.dead_cons dead580 <|
      CycleCode.dead_cons dead593 <|
      CycleCode.dead_cons dead628 <|
      CycleCode.dead_cons dead646 <|
      CycleCode.dead_cons dead651 <|
      CycleCode.dead_cons dead785 <|
      CycleCode.dead_cons dead832 <|
      CycleCode.dead_cons dead987 <|
      CycleCode.dead_cons dead1036 <|
      CycleCode.dead_cons dead1038 <|
      CycleCode.dead_cons dead1112 <|
      CycleCode.dead_cons dead1144 <|
      CycleCode.dead_cons dead1154 <|
      CycleCode.dead_cons dead1169 <|
      CycleCode.dead_cons dead1206 <|
      CycleCode.dead_cons dead1208 <|
      CycleCode.dead_cons dead1236 <|
      CycleCode.dead_cons dead1259 <|
      CycleCode.dead_cons dead1349 <|
      CycleCode.dead_cons dead1424 <|
      CycleCode.dead_cons dead1475 <|
      CycleCode.dead_cons dead1479 <|
      CycleCode.dead_cons dead1573 <|
      CycleCode.dead_cons dead1670 <|
      CycleCode.dead_cons dead1688 <|
      CycleCode.dead_cons dead1747 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1775 <|
      CycleCode.dead_cons dead1807 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
