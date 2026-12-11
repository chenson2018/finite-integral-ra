/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part100
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part146
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1026
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1280
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1429
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1446
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1529
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1639
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1774
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1794
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1795
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1795. -/
def lemmas1795 : List CycleCode.ChunkLemma :=
  [⟨8, 0o411124240143431110341341430411413440113241110434331140421443340, 0, 1, 3, 3,
    [0x01560835241, 0x10547812306, 0x20021403768, 0x31112603584], [0, 0, 1, 2, 3]⟩,
   ⟨8, 0o332141230414433340331132130143414310144441410311313430123344110, 0, 1, 2, 4,
    [0x41628403651, 0x50020571468, 0x60110425786, 0x70783642015, 0x81145712386, 0x90465781240,
    0xa0302158643], [0, 0, 0, 1, 2, 3, 4, 5, 1, 6, 6]⟩,
   ⟨8, 0o344321230131341410344144330314431430133234110431414340121443310, 0, 1, 2, 3,
    [0x91445781620, 0x51060571248, 0x71783426015, 0xb1161502784, 0x61110265784, 0xc0150462387,
    0xd0137125684, 0x40668203451, 0xa1306158423], [0, 1, 2, 2, 3, 4, 5, 6, 0, 1, 7, 7, 7, 8, 8]⟩]

/-- The networks of the lemmas of part 1795 are well formed and occur in no representation. -/
theorem dead1795 : ∀ p ∈ lemmas1795.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas100.map (fun l => (l.n, l.code)),
       lemmas146.map (fun l => (l.n, l.code)),
       lemmas1026.map (fun l => (l.n, l.code)),
       lemmas1280.map (fun l => (l.n, l.code)),
       lemmas1429.map (fun l => (l.n, l.code)),
       lemmas1446.map (fun l => (l.n, l.code)),
       lemmas1451.map (fun l => (l.n, l.code)),
       lemmas1529.map (fun l => (l.n, l.code)),
       lemmas1639.map (fun l => (l.n, l.code)),
       lemmas1774.map (fun l => (l.n, l.code)),
       lemmas1794.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 1), (10, 0), (8, 2), (9, 2), (7, 22), (2, 22), (5, 11), (4, 28), (0, 2), (10, 1),
       (3, 1), (6, 29), (1, 1), (0, 3)])
    (imports :=
      [(8, 0o114133410443433140231344420313113330144341110133333410143414310),
       (8, 0o141144410142124410312321430414312140134412110334234330144234310),
       (8, 0o413124440141433110441443440321311430132241210414341340143432110),
       (8, 0o343144130341131430141233410434311440323411330344324230311333430),
       (8, 0o131131410322143330311441230344112130343311430341444430143413410),
       (8, 0o114344310321432130313414230123431110334443230144343310132144410),
       (8, 0o133114310413223340432413140143413310314122430434243140333144330),
       (8, 0o114324310411443140143344110443331440131243410134433310133431310),
       (8, 0o424313140411443240131344110433431340143141310133433410413443340),
       (8, 0o431341340311133330114221110434231140331414330411324340433221140),
       (8, 0o113234410313441130143343110343323430142343410144433410141432410),
       (8, 0o311443430113143110333141130422343340241413220133412410343431330),
       (8, 0o431444440413322340313441130314343130132433110134244310142432310),
       (8, 0o331411330124334310414341240433144140143134310431333440434413340)])
    (CycleCode.dead_cons dead100 <|
      CycleCode.dead_cons dead146 <|
      CycleCode.dead_cons dead1026 <|
      CycleCode.dead_cons dead1280 <|
      CycleCode.dead_cons dead1429 <|
      CycleCode.dead_cons dead1446 <|
      CycleCode.dead_cons dead1451 <|
      CycleCode.dead_cons dead1529 <|
      CycleCode.dead_cons dead1639 <|
      CycleCode.dead_cons dead1774 <|
      CycleCode.dead_cons dead1794 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
