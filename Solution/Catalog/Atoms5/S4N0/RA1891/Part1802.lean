/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part90
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part129
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part151
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1046
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1445
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1554
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1616
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1617
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1756
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1771
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1798
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1800
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1801
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1802
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1802. -/
def lemmas1802 : List CycleCode.ChunkLemma :=
  [⟨8, 0o344333130132242410113344310314332130144323110433434440112434310, 0, 1, 3, 3,
    [0x00427083154, 0x10608543207, 0x21668543201, 0x30005402378, 0x41780723156, 0x51310578623,
    0x60638674501, 0x70432684570, 0x80021543078, 0x91101543287, 0xa0256437801, 0xb0030451278], [0,
    1, 2, 3, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
   ⟨8, 0o113324410331134130413433340411431140333213130424341340144343210, 0, 1, 2, 3,
    [0x10608765310, 0x30007613508, 0xc0106705381, 0xd0205637810, 0xe0406784153], [0, 1, 2, 3, 4,
    0, 1, 0, 1]⟩,
   ⟨8, 0o143313410411333440144333110421431440143134210443331440143343410, 0, 1, 2, 3,
    [0x10608273610, 0xc0107203681, 0x30002716308], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 1802 are well formed and occur in no representation. -/
theorem dead1802 : ∀ p ∈ lemmas1802.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas90.map (fun l => (l.n, l.code)),
       lemmas129.map (fun l => (l.n, l.code)),
       lemmas151.map (fun l => (l.n, l.code)),
       lemmas1046.map (fun l => (l.n, l.code)),
       lemmas1445.map (fun l => (l.n, l.code)),
       lemmas1554.map (fun l => (l.n, l.code)),
       lemmas1616.map (fun l => (l.n, l.code)),
       lemmas1617.map (fun l => (l.n, l.code)),
       lemmas1756.map (fun l => (l.n, l.code)),
       lemmas1771.map (fun l => (l.n, l.code)),
       lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1798.map (fun l => (l.n, l.code)),
       lemmas1800.map (fun l => (l.n, l.code)),
       lemmas1801.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 12), (13, 0), (3, 11), (10, 21), (3, 12), (8, 15), (2, 18), (9, 25), (5, 2), (4, 14),
       (0, 17), (1, 22), (11, 1), (12, 0), (6, 15)])
    (imports :=
      [(8, 0o331143130113344310341431130331413430413431340343441130114343410),
       (7, 0o143132010113440410313403130143013110330343430102443310),
       (8, 0o114222310334144130114344310414324140133214110432434340134433310),
       (7, 0o143144010313440430341303130131013410330441330204431320),
       (8, 0o411443440143132110444341440134243410312414330433334140142422310),
       (8, 0o144433310314243430331414130144444310113321410223444120133143210),
       (8, 0o123314410111433210331243130441331340134141410434321340143434310),
       (8, 0o121313410241333220131321410441331340143131410443331440143233410),
       (8, 0o431133440344133330114441410334114130433314340133344310143413310),
       (8, 0o134344110433344340114334310413333140144434110344433430114334410),
       (8, 0o111444310323124130341341230344443430113411410334234130134443310),
       (8, 0o431413440341313330141441410334441430433131340343144330143443410),
       (7, 0o143143010413140440332103130134013310230412320303414330),
       (7, 0o311343030112340110313301130144032110320433430103434210),
       (8, 0o442413340123331410434132240133143310144134310433313440131314310)])
    (CycleCode.dead_cons dead90 <|
      CycleCode.dead_cons dead129 <|
      CycleCode.dead_cons dead151 <|
      CycleCode.dead_cons dead1046 <|
      CycleCode.dead_cons dead1445 <|
      CycleCode.dead_cons dead1554 <|
      CycleCode.dead_cons dead1616 <|
      CycleCode.dead_cons dead1617 <|
      CycleCode.dead_cons dead1756 <|
      CycleCode.dead_cons dead1771 <|
      CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1798 <|
      CycleCode.dead_cons dead1800 <|
      CycleCode.dead_cons dead1801 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
