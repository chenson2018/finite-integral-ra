/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part154
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part375
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part421
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part602
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part651
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part794
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1069
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1078
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1106
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1186
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1224
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1279
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1371
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1746
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1750
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1752
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1761
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1761. -/
def lemmas1761 : List CycleCode.ChunkLemma :=
  [⟨8, 0o311331430411134140411331140343331130441311440331333430444331340, 0, 1, 3, 4,
    [0x01784326017, 0x10542803617, 0x20223604871, 0x31234206871, 0x41648620317, 0x50176421380],
    [0, 1, 2, 3, 4, 5, 4]⟩,
   ⟨8, 0o413134240113334110333443130143313310114333410434343140124434310, 0, 1, 3, 2,
    [0x60401482365, 0x31214203865], [0, 1]⟩,
   ⟨8, 0o331444330114344310344441130413444440133434110134443310134443310, 0, 1, 2, 4,
    [0x71327608314, 0x80000560138, 0x91324738601, 0xa0648736210, 0xb0668354170, 0xc1426483710,
    0xd0787403156], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o331442430441124340341211430421341440213411220132221110444133340, 0, 1, 4, 1,
    [0xe1043651708, 0xf1506853247, 0x101207265843, 0x111678641350, 0x120325308647,
    0x131618376405], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 1761 are well formed and occur in no representation. -/
theorem dead1761 : ∀ p ∈ lemmas1761.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas154.map (fun l => (l.n, l.code)),
       lemmas375.map (fun l => (l.n, l.code)),
       lemmas421.map (fun l => (l.n, l.code)),
       lemmas602.map (fun l => (l.n, l.code)),
       lemmas651.map (fun l => (l.n, l.code)),
       lemmas794.map (fun l => (l.n, l.code)),
       lemmas1069.map (fun l => (l.n, l.code)),
       lemmas1078.map (fun l => (l.n, l.code)),
       lemmas1106.map (fun l => (l.n, l.code)),
       lemmas1186.map (fun l => (l.n, l.code)),
       lemmas1224.map (fun l => (l.n, l.code)),
       lemmas1279.map (fun l => (l.n, l.code)),
       lemmas1371.map (fun l => (l.n, l.code)),
       lemmas1746.map (fun l => (l.n, l.code)),
       lemmas1750.map (fun l => (l.n, l.code)),
       lemmas1752.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 4), (5, 5), (11, 30), (15, 13), (8, 28), (10, 8), (5, 8), (2, 15), (12, 3), (1, 23),
       (1, 26), (9, 1), (3, 2), (13, 6), (4, 9), (0, 29), (14, 1), (7, 19), (0, 30), (6, 22)])
    (imports :=
      [(8, 0o111443310431441140311341330144441110344441430333434430131444310),
       (8, 0o413313140134133110333443330144434310143113410333344430113443310),
       (8, 0o413443340113134110413333140334443130113413310443334140134343410),
       (8, 0o431124340341114330413441440343311130344213430434143440134434310),
       (8, 0o113444110434433140131443310434444340133441310344344330113443410),
       (8, 0o313134430113144110433133140344313330444313440314414430344334130),
       (8, 0o133344410324134330141133210143434410133411410334313330144343310),
       (8, 0o344211130442331440323314430241322220131133410431331340411131340),
       (6, 0o144420010444200440132004410340044330100222410),
       (8, 0o131244110133134310314431330134423110223414320334344230114343310),
       (8, 0o414113440212242120434434140413312340344124130133443410142334310),
       (8, 0o241143420111432410443431140343411430314443430413343140342344130),
       (8, 0o414131440123433110331434230113213310344341130341343430143324410),
       (8, 0o342141230134433410443312340314414430344443130441334440123144410),
       (8, 0o334114430131344310324314330241111220231134420314431330344111130),
       (8, 0o331444330131134310144441310314441430233414120234344320134443310),
       (8, 0o343134430344113430114223410343114130143314410444123440343213430),
       (8, 0o141234310141433410321331430134421210123341310344334230133343410),
       (8, 0o123312410414433240331443130443434340133141410432343340143443310),
       (8, 0o112213210414433140313432130413424140333143130443343340123343410)])
    (CycleCode.dead_cons dead154 <|
      CycleCode.dead_cons dead375 <|
      CycleCode.dead_cons dead421 <|
      CycleCode.dead_cons dead602 <|
      CycleCode.dead_cons dead651 <|
      CycleCode.dead_cons dead794 <|
      CycleCode.dead_cons dead1069 <|
      CycleCode.dead_cons dead1078 <|
      CycleCode.dead_cons dead1106 <|
      CycleCode.dead_cons dead1186 <|
      CycleCode.dead_cons dead1224 <|
      CycleCode.dead_cons dead1279 <|
      CycleCode.dead_cons dead1371 <|
      CycleCode.dead_cons dead1746 <|
      CycleCode.dead_cons dead1750 <|
      CycleCode.dead_cons dead1752 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
