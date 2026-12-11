/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part898
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part899
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1489
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1535
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1671
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1750
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1859
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1943
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1954
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1981
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2242
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2246
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2253
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2429
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2582
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2585
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2592
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2601
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2602
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2602. -/
def lemmas2602 : List CycleCode.ChunkLemma :=
  [⟨8, 0o223431420434311240313343330441444140323333430111131210341443130, 0, 1, 3, 1,
    [0x00335108764, 0x10303248657, 0x21165203481], [0, 1, 2]⟩,
   ⟨8, 0o133134410144223310114343410314414130413324140434234140343443330, 0, 1, 2, 2,
    [0x30146027381, 0x41147062381, 0x50031270648, 0x60130276184, 0x70034512708, 0x80264120837,
    0x91272460813, 0xa0300048237, 0xb0314208753, 0xc0040237518, 0xd0010275438, 0xe1045017328,
    0xf1027134608, 0x100220431867, 0x110143572180], [0, 1, 2, 3, 4, 2, 4, 5, 6, 7, 6, 8, 8, 8, 9,
    9, 10, 11, 10, 12, 13, 14, 12, 14]⟩,
   ⟨8, 0o441432340343443430413441440313343130144343110342443430133434410, 0, 1, 4, 2,
    [0x120417082364, 0x130073412068, 0x141024035168, 0x150363078412, 0x161132170486,
    0x170013042568], [0, 1, 2, 3, 4, 4, 5, 5]⟩]

/-- The networks of the lemmas of part 2602 are well formed and occur in no representation. -/
theorem dead2602 : ∀ p ∈ lemmas2602.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas898.map (fun l => (l.n, l.code)),
       lemmas899.map (fun l => (l.n, l.code)),
       lemmas1489.map (fun l => (l.n, l.code)),
       lemmas1535.map (fun l => (l.n, l.code)),
       lemmas1671.map (fun l => (l.n, l.code)),
       lemmas1750.map (fun l => (l.n, l.code)),
       lemmas1859.map (fun l => (l.n, l.code)),
       lemmas1943.map (fun l => (l.n, l.code)),
       lemmas1954.map (fun l => (l.n, l.code)),
       lemmas1981.map (fun l => (l.n, l.code)),
       lemmas2220.map (fun l => (l.n, l.code)),
       lemmas2242.map (fun l => (l.n, l.code)),
       lemmas2246.map (fun l => (l.n, l.code)),
       lemmas2253.map (fun l => (l.n, l.code)),
       lemmas2429.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2582.map (fun l => (l.n, l.code)),
       lemmas2585.map (fun l => (l.n, l.code)),
       lemmas2590.map (fun l => (l.n, l.code)),
       lemmas2592.map (fun l => (l.n, l.code)),
       lemmas2601.map (fun l => (l.n, l.code))])
    (refs :=
      [(20, 0), (11, 2), (17, 2), (14, 11), (14, 12), (20, 2), (13, 20), (0, 23), (12, 19),
       (8, 2), (15, 6), (3, 15), (2, 18), (6, 23), (9, 27), (10, 20), (7, 0), (1, 0), (19, 9),
       (16, 16), (5, 8), (18, 16), (20, 3), (4, 25)])
    (imports :=
      [(8, 0o123144410343243230311113430341413130334421430234411320343144330),
       (8, 0o314314430341414130433334440333331330244143320424133440244334220),
       (8, 0o341343130431414440143411310434431440322443330313144230114142110),
       (8, 0o441332440321412430343231230341431430124343410112121210242344120),
       (8, 0o433142340314123330444243140232214420313414330112222110233423120),
       (8, 0o141343210443242440332111430413133340342422130423413440222112220),
       (8, 0o341412330343324430324111430142343210224134420242212220234134420),
       (8, 0o311413230141342110343421430443241440331133430423443340222221220),
       (8, 0o422314140414233240432142140314334330234122120324314330113434210),
       (8, 0o441313140124133410333341230442334340244113420243332420113434410),
       (5, 0o413300040134000110430003340100034310),
       (8, 0o443243140141313410323443430244321220221433420313144230113431110),
       (8, 0o413314240334432130434423340111134310342144130324341430222212220),
       (8, 0o344341230344432430341424430331234430112441310311341130222222120),
       (8, 0o133441110344132330434423440313244330141414110321343430212221220),
       (8, 0o433124240314131330132423110434214340332212330424344340221222220),
       (8, 0o314422330433234140342434330124143410224222220222344220134314210),
       (8, 0o313142430114123110343243130342414430423413440232222220243443320),
       (8, 0o212344320313441130444332140121333410141444210334431430431331340),
       (8, 0o412334440341432130313432430314231130441343140344344430142321410),
       (8, 0o131443210443434340331431430134243310341441330323344430124321210),
       (8, 0o334144430441341340343144430412311440123433110314412230341433130),
       (8, 0o133342410443143340214233420413333140434414140132423310143334310),
       (8, 0o413344240431132140344343330144331410343414430314334430122433110)])
    (CycleCode.dead_cons dead898 <|
      CycleCode.dead_cons dead899 <|
      CycleCode.dead_cons dead1489 <|
      CycleCode.dead_cons dead1535 <|
      CycleCode.dead_cons dead1671 <|
      CycleCode.dead_cons dead1750 <|
      CycleCode.dead_cons dead1859 <|
      CycleCode.dead_cons dead1943 <|
      CycleCode.dead_cons dead1954 <|
      CycleCode.dead_cons dead1981 <|
      CycleCode.dead_cons dead2220 <|
      CycleCode.dead_cons dead2242 <|
      CycleCode.dead_cons dead2246 <|
      CycleCode.dead_cons dead2253 <|
      CycleCode.dead_cons dead2429 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2582 <|
      CycleCode.dead_cons dead2585 <|
      CycleCode.dead_cons dead2590 <|
      CycleCode.dead_cons dead2592 <|
      CycleCode.dead_cons dead2601 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
