/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part259
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part262
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part266
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1078
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1306
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1334
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1336
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1454
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1518
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1621
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1704
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1757
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1775
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1782
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1832
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1854
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1854. -/
def lemmas1854 : List CycleCode.ChunkLemma :=
  [⟨8, 0o434331440314433330441444140312234430133341110431342340143423310, 0, 1, 4, 3,
    [0x01200352810, 0x11200013852, 0x10000015268], [0, 0, 1, 1, 0, 0, 0, 0, 2]⟩,
   ⟨8, 0o443321440343231430442133440123333410143222210311313430141333110, 0, 1, 4, 4,
    [0x20154761083, 0x30336408571, 0x41618754306, 0x50443785106, 0x61157632481, 0x70782614035,
    0x80638471506, 0x91253064871, 0xa1473584160, 0xb0104365187, 0xc1574851360, 0xd1113046785,
    0xe0300068743, 0xf0115634087, 0x100780165743, 0x110648362015, 0x121146053187, 0x10200345801,
    0x130560812435, 0x141260517834, 0x151410587634, 0x161206751834, 0x170364208315,
    0x181628346715, 0x190136517482], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 12, 15,
    15, 12, 16, 17, 18, 19, 20, 21, 22, 0, 1, 23, 10, 11, 14, 24, 0, 1, 2, 3, 6, 7, 8, 9, 17]⟩]

/-- The networks of the lemmas of part 1854 are well formed and occur in no representation. -/
theorem dead1854 : ∀ p ∈ lemmas1854.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas258.map (fun l => (l.n, l.code)),
       lemmas259.map (fun l => (l.n, l.code)),
       lemmas262.map (fun l => (l.n, l.code)),
       lemmas266.map (fun l => (l.n, l.code)),
       lemmas378.map (fun l => (l.n, l.code)),
       lemmas460.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1078.map (fun l => (l.n, l.code)),
       lemmas1306.map (fun l => (l.n, l.code)),
       lemmas1334.map (fun l => (l.n, l.code)),
       lemmas1336.map (fun l => (l.n, l.code)),
       lemmas1454.map (fun l => (l.n, l.code)),
       lemmas1518.map (fun l => (l.n, l.code)),
       lemmas1621.map (fun l => (l.n, l.code)),
       lemmas1704.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1757.map (fun l => (l.n, l.code)),
       lemmas1775.map (fun l => (l.n, l.code)),
       lemmas1782.map (fun l => (l.n, l.code)),
       lemmas1832.map (fun l => (l.n, l.code))])
    (refs :=
      [(15, 3), (19, 0), (17, 20), (18, 23), (1, 17), (7, 9), (4, 22), (16, 16), (7, 3), (7, 4),
       (2, 8), (7, 10), (7, 18), (9, 8), (6, 16), (1, 0), (10, 0), (3, 29), (0, 28), (11, 11),
       (13, 15), (13, 17), (8, 18), (14, 31), (5, 30), (12, 29)])
    (imports :=
      [(6, 0o311440030113300110434001140430043340100434310),
       (6, 0o143340010443300440131003410440033340100431410),
       (8, 0o443131440343311430414133440311313130144334110431111440341334330),
       (8, 0o313343430411343140314333130434131140124434310413434240143314110),
       (8, 0o311431430111433110344331130334441430143344310441334440143343410),
       (8, 0o131433410334433330241441320144444410133341410133344310143443310),
       (8, 0o343234130342411430423143440114322210214343120144114110311434430),
       (8, 0o144143310232112420341334330314112430314411130333134130432314340),
       (8, 0o313443330114441110334343130144444310113444410333434130131443310),
       (8, 0o344333130441443440143314410313431430144343110233433420113144310),
       (8, 0o431413340341344330331441430133341310434131340413443340134434110),
       (8, 0o331314430144313310344331430334434430144134310414134440243344120),
       (8, 0o413143340434134140134133310134414310341414330443314440134341410),
       (8, 0o314413130414443140413344140344344130314143430233434120113434310),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o134314110344314330341444430133334410333131330444143340214433420),
       (8, 0o441313340113433410311341130344333130444141440333334430133434310),
       (8, 0o314233430311444130313444130213321120132343110133443310144432310),
       (8, 0o343144430144433410441333440313314430344441130314333430243334120),
       (8, 0o113243310411333140414333140334121130212434320143334110433312440),
       (8, 0o144314310413344440131334110133433310144131310144433410134344410),
       (8, 0o113143410433144140134333310211413320344414130433431440144344310),
       (8, 0o134134410344443330311444430113314110334341130144443310143434410),
       (8, 0o421133340233134220131321310431313340143311310443331440134233410),
       (8, 0o412224240411134140144332110344321430344214430134334410124334310),
       (8, 0o344311130334412430144124310134334410312144330421114140412232240)])
    (CycleCode.dead_cons dead258 <|
      CycleCode.dead_cons dead259 <|
      CycleCode.dead_cons dead262 <|
      CycleCode.dead_cons dead266 <|
      CycleCode.dead_cons dead378 <|
      CycleCode.dead_cons dead460 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1078 <|
      CycleCode.dead_cons dead1306 <|
      CycleCode.dead_cons dead1334 <|
      CycleCode.dead_cons dead1336 <|
      CycleCode.dead_cons dead1454 <|
      CycleCode.dead_cons dead1518 <|
      CycleCode.dead_cons dead1621 <|
      CycleCode.dead_cons dead1704 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1757 <|
      CycleCode.dead_cons dead1775 <|
      CycleCode.dead_cons dead1782 <|
      CycleCode.dead_cons dead1832 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
