/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part947
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part948
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2001
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2311
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2327
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2371
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2412
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2429
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2434
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2442
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2500
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2516
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2521
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2523
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2525
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2526
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2526. -/
def lemmas2526 : List CycleCode.ChunkLemma :=
  [⟨7, 0o111343010341330130312401430134031110440432340103344410, 0, 1, 3, 2, [0x00124360175,
    0x10504763152, 0x21501735264, 0x30156432071, 0x20001462537, 0x40647013625, 0x50637604152], [0,
    1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o431343440321143330311141230244331120443411440313414430143433110, 0, 1, 2, 2,
    [0x61152104786, 0x70064025178, 0x81126450781, 0x91003615278, 0xa1143712580, 0x60125014783,
    0x90016302578, 0xb0013406278, 0x71034152078, 0x80153421780, 0xa0146705281, 0xc0136140287,
    0xd0160241387], [0, 1, 2, 0, 1, 2, 3, 4, 3, 5, 5, 6, 7, 8, 9, 8, 9, 10, 6, 11, 12]⟩,
   ⟨8, 0o144133310133144410313134330443113140244313420123413410234314220, 0, 1, 3, 2,
    [0xe1785476301, 0xf0413780456, 0x100504831576, 0x111648106573, 0x120164537180, 0x131246753801,
    0x141376048153, 0x151010657348, 0x161400683074, 0x171467380452, 0x180246703825,
    0x191571854306, 0x1a0441387506, 0x1b0464083752, 0x1c0554867310], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    8, 8, 9, 0, 10, 2, 3, 11, 4, 5, 12, 13, 0, 14, 1]⟩]

/-- The networks of the lemmas of part 2526 are well formed and occur in no representation. -/
theorem dead2526 : ∀ p ∈ lemmas2526.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas947.map (fun l => (l.n, l.code)),
       lemmas948.map (fun l => (l.n, l.code)),
       lemmas2001.map (fun l => (l.n, l.code)),
       lemmas2311.map (fun l => (l.n, l.code)),
       lemmas2327.map (fun l => (l.n, l.code)),
       lemmas2371.map (fun l => (l.n, l.code)),
       lemmas2412.map (fun l => (l.n, l.code)),
       lemmas2429.map (fun l => (l.n, l.code)),
       lemmas2434.map (fun l => (l.n, l.code)),
       lemmas2442.map (fun l => (l.n, l.code)),
       lemmas2500.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2516.map (fun l => (l.n, l.code)),
       lemmas2519.map (fun l => (l.n, l.code)),
       lemmas2521.map (fun l => (l.n, l.code)),
       lemmas2522.map (fun l => (l.n, l.code)),
       lemmas2523.map (fun l => (l.n, l.code)),
       lemmas2525.map (fun l => (l.n, l.code))])
    (refs :=
      [(15, 10), (12, 3), (17, 0), (16, 1), (12, 12), (12, 13), (17, 1), (14, 14), (7, 0), (1, 1),
       (4, 28), (0, 30), (0, 31), (1, 0), (9, 20), (6, 10), (8, 17), (13, 7), (12, 15), (14, 4),
       (5, 15), (13, 12), (11, 0), (2, 10), (3, 11), (17, 2), (17, 3), (10, 15), (15, 4)])
    (imports :=
      [(8, 0o113444110314213130143143110344144430133423410234114320113413310),
       (8, 0o433413440113231310412243140141343110341122430343321430141431410),
       (8, 0o143434310244332420113343410311444130114333110414331140132444110),
       (8, 0o134132310113344310314324130141313110444334440312431430234234120),
       (8, 0o142311310323441430143432210344333430114143410311444130131334110),
       (8, 0o314334130434214140314134330413434140231324120344113330114341410),
       (8, 0o113442410413311140134233110432443340112434310232122120241342320),
       (8, 0o231344220343412330141421410134133410132441310324144330122212210),
       (8, 0o131131410244323320441231440342114430321331430241222220243311420),
       (8, 0o441313240131341410341321330144231410142131410323434430221222220),
       (8, 0o213342420433114140434133340412133340121414110232112220244311320),
       (8, 0o441433240231432420324111330314241230142344110423314440222122220),
       (8, 0o142342310423124440413232240342133130124413410242222220134314410),
       (8, 0o312412430131324110434242340422141340423134240232222220244413320),
       (8, 0o212314220431141140343142330114431410433113140334414330221443320),
       (8, 0o432231440114413310234412120314424330134344110331144330143144310),
       (8, 0o134233410143343310421144440411323240134331110413411340143434110),
       (8, 0o141443310243123420231431420344343330114411410313244130133334110),
       (8, 0o313144430344311130141233410144414410313431430224124120341343230),
       (8, 0o434311440114333310312444130124134110333132230421344340243413220),
       (8, 0o143143110343314430142433410144313410233432420133144310114333310),
       (8, 0o231434220344314330114431410314344130132334110334144330124332310),
       (6, 0o343140030341400430313003430410011140300443130),
       (8, 0o141341110124334410133121210412234340142433110431312440414222340),
       (8, 0o341424330143111410312341430432343140121212310224132220331431230),
       (8, 0o423314140214323220213413120414134140314133130344244130313114430),
       (8, 0o342431330423124440411432240223143120431311240311243330434311140),
       (8, 0o341311130114434410343321130122334410112143210431332140314232330),
       (8, 0o341411330134431410121231310134444210133141310441324340231343420)])
    (CycleCode.dead_cons dead947 <|
      CycleCode.dead_cons dead948 <|
      CycleCode.dead_cons dead2001 <|
      CycleCode.dead_cons dead2311 <|
      CycleCode.dead_cons dead2327 <|
      CycleCode.dead_cons dead2371 <|
      CycleCode.dead_cons dead2412 <|
      CycleCode.dead_cons dead2429 <|
      CycleCode.dead_cons dead2434 <|
      CycleCode.dead_cons dead2442 <|
      CycleCode.dead_cons dead2500 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2516 <|
      CycleCode.dead_cons dead2519 <|
      CycleCode.dead_cons dead2521 <|
      CycleCode.dead_cons dead2522 <|
      CycleCode.dead_cons dead2523 <|
      CycleCode.dead_cons dead2525 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
