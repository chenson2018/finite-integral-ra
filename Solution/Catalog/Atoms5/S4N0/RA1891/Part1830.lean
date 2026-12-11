/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part528
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part536
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part630
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part635
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part774
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part781
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1172
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1395
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1502
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1619
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1637
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1744
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1768
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1772
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1775
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1776
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1779
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1785
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1813
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1818
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1823
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1829
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1830
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1830. -/
def lemmas1830 : List CycleCode.ChunkLemma :=
  [⟨8, 0o414431140131421110434444340133341310344344330111243410211434120, 0, 1, 1, 3,
    [0x01134625087, 0x11638674250, 0x20112376584, 0x30075206148, 0x41054627138, 0x51064752138,
    0x60175123684, 0x71342138075, 0x81156127384, 0x91475681234, 0xa1165037482, 0xb1137516084,
    0xc1127541380, 0xd1015743208], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
   ⟨8, 0o341411330314414430314431130344444130133144410331144330134343310, 0, 1, 4, 2,
    [0xe1638150674, 0xf0221503864, 0x101571835264], [0, 1, 1, 2, 0]⟩,
   ⟨8, 0o343114330341414430314333430214211120344144130334134430134324310, 0, 1, 4, 3,
    [0x110363178540, 0x121785273610, 0x130668472310, 0x140206712835, 0x150226107835,
    0x161787513640, 0x171020146758], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o334414330244311320441314440343144430311131430444133140331111430, 0, 1, 1, 2,
    [0x180037046128, 0x190060172348, 0x1a1037251648, 0x1b1547823016], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 1830 are well formed and occur in no representation. -/
theorem dead1830 : ∀ p ∈ lemmas1830.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas175.map (fun l => (l.n, l.code)),
       lemmas226.map (fun l => (l.n, l.code)),
       lemmas229.map (fun l => (l.n, l.code)),
       lemmas528.map (fun l => (l.n, l.code)),
       lemmas536.map (fun l => (l.n, l.code)),
       lemmas630.map (fun l => (l.n, l.code)),
       lemmas635.map (fun l => (l.n, l.code)),
       lemmas774.map (fun l => (l.n, l.code)),
       lemmas781.map (fun l => (l.n, l.code)),
       lemmas1172.map (fun l => (l.n, l.code)),
       lemmas1395.map (fun l => (l.n, l.code)),
       lemmas1502.map (fun l => (l.n, l.code)),
       lemmas1619.map (fun l => (l.n, l.code)),
       lemmas1637.map (fun l => (l.n, l.code)),
       lemmas1744.map (fun l => (l.n, l.code)),
       lemmas1768.map (fun l => (l.n, l.code)),
       lemmas1772.map (fun l => (l.n, l.code)),
       lemmas1775.map (fun l => (l.n, l.code)),
       lemmas1776.map (fun l => (l.n, l.code)),
       lemmas1779.map (fun l => (l.n, l.code)),
       lemmas1785.map (fun l => (l.n, l.code)),
       lemmas1813.map (fun l => (l.n, l.code)),
       lemmas1818.map (fun l => (l.n, l.code)),
       lemmas1823.map (fun l => (l.n, l.code)),
       lemmas1829.map (fun l => (l.n, l.code))])
    (refs :=
      [(21, 3), (0, 4), (24, 0), (1, 31), (20, 2), (18, 21), (17, 19), (15, 3), (19, 29),
       (12, 13), (23, 1), (2, 7), (22, 4), (14, 24), (24, 1), (4, 5), (5, 28), (10, 0), (9, 4),
       (3, 10), (24, 2), (13, 20), (7, 31), (6, 22), (16, 6), (11, 16), (8, 3), (24, 5)])
    (imports :=
      [(8, 0o114431310443423140311234430312443130311341130111222110233341120),
       (8, 0o113144310222231120343113230341112430434423440314311330331114130),
       (8, 0o141243310334433430413111340414424140133443110143314310233143420),
       (8, 0o131414410441444340141331410123141410233141220334433330244313320),
       (8, 0o313134130443413140332143430414313340134342110344114330113434410),
       (8, 0o431321440334413330141341310334434430143241310341134430143443410),
       (8, 0o113444410443114140142333410344343430131412410234134320144331310),
       (8, 0o441143340143143410342131430433413440141412310133413410133341310),
       (8, 0o133141310233144320113443310443413140333413430411443340134443110),
       (8, 0o134143310113343310423144140434313240134433310443414340133434410),
       (8, 0o111344310341313130314111430313431130344434130144113410333144430),
       (8, 0o343133130113143410313433130224413120144313210143444410113344410),
       (8, 0o434143140131341310334134330413411340342434130333413430111342310),
       (8, 0o314312430134334110334144330144334310433134440132314310144433310),
       (8, 0o441433440213431420311131130443443140343341430413313440141343110),
       (8, 0o343114430413214440311333130344413130343121430124134410144343210),
       (8, 0o133314110243413320411423440113433110344141130334143430113244310),
       (8, 0o113134410413124140433413140143313310114313410334243130244134320),
       (8, 0o134414310331444330143444310143441410133143410134443310134443310),
       (8, 0o143411410144334410312423430114344110333132130441344340144233410),
       (8, 0o431344340314213330411141140334334130434421340314114330133434110),
       (8, 0o433143440143213310143433410344313430314423430313144130143334110),
       (8, 0o114441310331444130414444340313141130123444110331443230234413320),
       (8, 0o441313340123443410313441230344133130444143440333444430133414310),
       (8, 0o413413240343412130113413410434243140132143310423144340122122210),
       (8, 0o113344210334111130441323340144134410342411430324134430221212220),
       (8, 0o343134230143432410134323410423213340142344210324333430222222220),
       (8, 0o343414330113434410331243130433443340113141310414323140134443110)])
    (CycleCode.dead_cons dead175 <|
      CycleCode.dead_cons dead226 <|
      CycleCode.dead_cons dead229 <|
      CycleCode.dead_cons dead528 <|
      CycleCode.dead_cons dead536 <|
      CycleCode.dead_cons dead630 <|
      CycleCode.dead_cons dead635 <|
      CycleCode.dead_cons dead774 <|
      CycleCode.dead_cons dead781 <|
      CycleCode.dead_cons dead1172 <|
      CycleCode.dead_cons dead1395 <|
      CycleCode.dead_cons dead1502 <|
      CycleCode.dead_cons dead1619 <|
      CycleCode.dead_cons dead1637 <|
      CycleCode.dead_cons dead1744 <|
      CycleCode.dead_cons dead1768 <|
      CycleCode.dead_cons dead1772 <|
      CycleCode.dead_cons dead1775 <|
      CycleCode.dead_cons dead1776 <|
      CycleCode.dead_cons dead1779 <|
      CycleCode.dead_cons dead1785 <|
      CycleCode.dead_cons dead1813 <|
      CycleCode.dead_cons dead1818 <|
      CycleCode.dead_cons dead1823 <|
      CycleCode.dead_cons dead1829 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
