/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part141
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part169
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part237
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part297
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part532
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1091
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1182
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1352
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1596
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1779
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1783
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1785
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1790
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1794
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1797
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1799
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1800
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1800. -/
def lemmas1800 : List CycleCode.ChunkLemma :=
  [⟨7, 0o311343030112340110313301130144032110320433430103434210, 0, 1, 4, 2, [0x00340627531,
    0x11542765301, 0x20412476350, 0x30225604713, 0x40637501264, 0x51002431567, 0x60014035267,
    0x70104321576], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨8, 0o131344410131434310341411330444331440131441410334344330144131310, 0, 1, 3, 2,
    [0x81416082547, 0x91472586310, 0xa0105743281, 0xb0004726318, 0xc1520851374, 0xd0520831547,
    0xe1781704532, 0xf1047253018], [0, 1, 2, 3, 4, 5, 4, 6, 7]⟩,
   ⟨8, 0o112431310313331130112442110234343120143332310441344440131433410, 0, 1, 4, 2,
    [0x100010367528, 0x111030765428, 0x121235216807, 0x130164107583, 0x140464780312,
    0x150415782603, 0x160020673418, 0x170547813206], [0, 1, 0, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 1800 are well formed and occur in no representation. -/
theorem dead1800 : ∀ p ∈ lemmas1800.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas141.map (fun l => (l.n, l.code)),
       lemmas169.map (fun l => (l.n, l.code)),
       lemmas237.map (fun l => (l.n, l.code)),
       lemmas297.map (fun l => (l.n, l.code)),
       lemmas388.map (fun l => (l.n, l.code)),
       lemmas532.map (fun l => (l.n, l.code)),
       lemmas1091.map (fun l => (l.n, l.code)),
       lemmas1182.map (fun l => (l.n, l.code)),
       lemmas1352.map (fun l => (l.n, l.code)),
       lemmas1596.map (fun l => (l.n, l.code)),
       lemmas1779.map (fun l => (l.n, l.code)),
       lemmas1783.map (fun l => (l.n, l.code)),
       lemmas1785.map (fun l => (l.n, l.code)),
       lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1790.map (fun l => (l.n, l.code)),
       lemmas1794.map (fun l => (l.n, l.code)),
       lemmas1797.map (fun l => (l.n, l.code)),
       lemmas1799.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 11), (15, 0), (11, 12), (14, 3), (16, 0), (17, 0), (17, 1), (17, 2), (3, 9), (5, 11),
       (17, 3), (7, 7), (4, 0), (2, 8), (6, 22), (8, 16), (10, 16), (0, 11), (9, 30), (1, 4),
       (10, 22), (9, 31), (13, 31), (17, 4)])
    (imports :=
      [(8, 0o311313330324441130313141230121334110122143210133411210431432340),
       (8, 0o141144410142124410312321430414312140134412110334234330144234310),
       (8, 0o332443130113122310313132130122443110133413210143212310412343440),
       (8, 0o232113120341331330311412430341411130333131430223341320411143240),
       (8, 0o214411320342143130432314440123342310343112230311433430133133110),
       (8, 0o243134320114242410441143140311214430432321140414411340132422110),
       (8, 0o314334230331113130442344340111231410232312120324131330123422210),
       (8, 0o342144330313131430141212110322313430324411230334322230131134310),
       (8, 0o412433340343141130441432440122143410133311210443442340131313410),
       (8, 0o341143330113144410313311130422413140143413210413432440134143110),
       (8, 0o143133110334144430134443310441414340133314410133441310214443320),
       (8, 0o343411330143441410413443440413143140133143110331443330231413320),
       (8, 0o411413340411134140324331130334441230433114340433334340134343310),
       (8, 0o311314430311134130324411130344331230444114440334344430144134310),
       (8, 0o234134220313344330314434130411413140433334140314441330124343110),
       (8, 0o134343310344333330114424410313334130144434110143343410233234420),
       (8, 0o143144210313444430341143130133313410131441310224413320124431210),
       (8, 0o434121340413433340112444110414413140122242110411344240133442110),
       (8, 0o113414310234231120342343330421144440211122220314331130431411140),
       (8, 0o131132310432112340114241310344312130134314410212124320132434110),
       (8, 0o113133310213243120134133110412213340314324130413412140433324140),
       (8, 0o412431440122341110331342230234142320341331330131434410341411330),
       (8, 0o433134240133314310131333310421113340244331220414131440224314120),
       (8, 0o214233120314331130242434120441324440133332410433341340111333310)])
    (CycleCode.dead_cons dead141 <|
      CycleCode.dead_cons dead169 <|
      CycleCode.dead_cons dead237 <|
      CycleCode.dead_cons dead297 <|
      CycleCode.dead_cons dead388 <|
      CycleCode.dead_cons dead532 <|
      CycleCode.dead_cons dead1091 <|
      CycleCode.dead_cons dead1182 <|
      CycleCode.dead_cons dead1352 <|
      CycleCode.dead_cons dead1596 <|
      CycleCode.dead_cons dead1779 <|
      CycleCode.dead_cons dead1783 <|
      CycleCode.dead_cons dead1785 <|
      CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1790 <|
      CycleCode.dead_cons dead1794 <|
      CycleCode.dead_cons dead1797 <|
      CycleCode.dead_cons dead1799 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
