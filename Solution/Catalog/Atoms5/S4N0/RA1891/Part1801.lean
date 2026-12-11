/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part116
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part124
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part133
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part141
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part142
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1018
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1020
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1050
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1452
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1659
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1779
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1791
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1794
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1796
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1798
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1800
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1801
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1801. -/
def lemmas1801 : List CycleCode.ChunkLemma :=
  [⟨7, 0o143132010113440410313403130143013110330343430102443310, 0, 1, 3, 2, [0x00204325701,
    0x10607415623, 0x20776431052, 0x30005302417, 0x40546753201, 0x50103514270], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨8, 0o314211330313424130313314130244323120423143440211234220134133110, 0, 1, 4, 4,
    [0x61648035716, 0x71116054783, 0x80171042586, 0x90453780426, 0xa0575834620, 0xb0784367502,
    0xc1057402368], [0, 1, 2, 3, 0, 4, 0, 5, 1, 6]⟩,
   ⟨8, 0o243122320413443440431213140332413330131241310232422320133141310, 0, 1, 4, 4,
    [0x90437280654, 0xa0523876450, 0xb0786742305, 0xd1063012548, 0xe1123061584], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o432134340114414310241442120434214440332341330124144310134422210, 0, 1, 3, 3,
    [0xf1076501238, 0x101638251067, 0x111115376280, 0x91464581723, 0x121137156280, 0xb1787435612,
    0x130172160583, 0x140067102538, 0xa1556847321, 0x150451687230], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9]⟩]

/-- The networks of the lemmas of part 1801 are well formed and occur in no representation. -/
theorem dead1801 : ∀ p ∈ lemmas1801.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas108.map (fun l => (l.n, l.code)),
       lemmas116.map (fun l => (l.n, l.code)),
       lemmas124.map (fun l => (l.n, l.code)),
       lemmas133.map (fun l => (l.n, l.code)),
       lemmas141.map (fun l => (l.n, l.code)),
       lemmas142.map (fun l => (l.n, l.code)),
       lemmas1018.map (fun l => (l.n, l.code)),
       lemmas1020.map (fun l => (l.n, l.code)),
       lemmas1050.map (fun l => (l.n, l.code)),
       lemmas1451.map (fun l => (l.n, l.code)),
       lemmas1452.map (fun l => (l.n, l.code)),
       lemmas1659.map (fun l => (l.n, l.code)),
       lemmas1779.map (fun l => (l.n, l.code)),
       lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1791.map (fun l => (l.n, l.code)),
       lemmas1794.map (fun l => (l.n, l.code)),
       lemmas1796.map (fun l => (l.n, l.code)),
       lemmas1798.map (fun l => (l.n, l.code)),
       lemmas1800.map (fun l => (l.n, l.code))])
    (refs :=
      [(18, 0), (16, 1), (14, 10), (13, 21), (15, 2), (17, 1), (11, 8), (4, 12), (3, 30),
       (12, 22), (18, 2), (8, 18), (1, 17), (6, 10), (0, 20), (7, 22), (10, 7), (8, 19), (2, 29),
       (5, 31), (9, 16), (5, 30)])
    (imports :=
      [(7, 0o311343030112340110313301130144032110320433430103434210),
       (8, 0o341423330324312430314131230433444140131234310133113310132341310),
       (8, 0o334231130433211340334114330431123340143324310431111440311113330),
       (7, 0o143144010313440430341303130131013410330441330204431320),
       (8, 0o431314340313123330122321110134433210134112310334234330133244310),
       (7, 0o143143010413140440332103130134013310230412320303414330),
       (8, 0o142433110314432430414132140122444110144344210143312410212344420),
       (8, 0o214313220341414130144344410413131440342144130423133440124412210),
       (8, 0o134114310142342310311444430433112140314131330434443140132414310),
       (8, 0o113133310213243120134133110412213340314324130413412140433324140),
       (8, 0o112431310313331130112442110234343120143332310441344440131433410),
       (8, 0o311144430214334120321341130334414230131431310134334310144441310),
       (8, 0o141414310341243430432141440143341310333122430414413340133433110),
       (8, 0o443331440141443410141333410222331420143341210311432430143333110),
       (8, 0o143213410144434410411333440334124130232141320333334330144312310),
       (8, 0o344341330131334410331344330122431310144431210411332440134444110),
       (8, 0o143423110134443410112343310331444130113242310343431130313443430),
       (8, 0o343114130341133430134223410341411330333114430124321310413243240),
       (8, 0o143342210343414430311413430113333110333441130222143320424133240),
       (8, 0o344334130142133410114334410413432140432314140344333330113342410),
       (8, 0o414414340433314140114334310242343120133134410444132340134333410),
       (8, 0o414314440134131110444444340132334410313114330324342130241433220)])
    (CycleCode.dead_cons dead108 <|
      CycleCode.dead_cons dead116 <|
      CycleCode.dead_cons dead124 <|
      CycleCode.dead_cons dead133 <|
      CycleCode.dead_cons dead141 <|
      CycleCode.dead_cons dead142 <|
      CycleCode.dead_cons dead1018 <|
      CycleCode.dead_cons dead1020 <|
      CycleCode.dead_cons dead1050 <|
      CycleCode.dead_cons dead1451 <|
      CycleCode.dead_cons dead1452 <|
      CycleCode.dead_cons dead1659 <|
      CycleCode.dead_cons dead1779 <|
      CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1791 <|
      CycleCode.dead_cons dead1794 <|
      CycleCode.dead_cons dead1796 <|
      CycleCode.dead_cons dead1798 <|
      CycleCode.dead_cons dead1800 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
