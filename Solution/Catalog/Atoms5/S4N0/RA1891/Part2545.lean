/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part337
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1265
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2247
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2266
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2287
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2289
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2413
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2438
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2462
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2501
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2544
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2545
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2545. -/
def lemmas2545 : List CycleCode.ChunkLemma :=
  [⟨8, 0o314141330413344140344334130134113410133434310441434340134313410, 0, 1, 3, 2,
    [0x01234562801, 0x11638425601, 0x20061750428, 0x31557810462], [0, 0, 1, 1, 1, 2, 3, 3]⟩,
   ⟨8, 0o143314410334444430414333340434434140131144310334434330144341310, 0, 1, 2, 4,
    [0x41171065483], [0, 0]⟩,
   ⟨8, 0o114324310234143120314234330143434110131214410434423340333341330, 0, 1, 4, 4,
    [0x50608163547, 0x60618036457, 0x71414586730, 0x81275416830, 0x91217654830, 0xa0101347586],
    [0, 1, 2, 0, 3, 4, 5]⟩,
   ⟨8, 0o121321410341433230434141440334331330144244310311314430143434110, 0, 1, 4, 3,
    [0xb0300148036, 0xc1300058163, 0xd1174063185, 0xe1412083674, 0xb1300048163, 0xf1785612043,
    0x100001432658], [0, 1, 0, 2, 3, 4, 4, 5, 5, 5, 0, 1, 0, 0, 0, 2, 6]⟩]

/-- The networks of the lemmas of part 2545 are well formed and occur in no representation. -/
theorem dead2545 : ∀ p ∈ lemmas2545.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas337.map (fun l => (l.n, l.code)),
       lemmas1265.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2247.map (fun l => (l.n, l.code)),
       lemmas2266.map (fun l => (l.n, l.code)),
       lemmas2287.map (fun l => (l.n, l.code)),
       lemmas2289.map (fun l => (l.n, l.code)),
       lemmas2413.map (fun l => (l.n, l.code)),
       lemmas2438.map (fun l => (l.n, l.code)),
       lemmas2462.map (fun l => (l.n, l.code)),
       lemmas2501.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2544.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 16), (0, 17), (1, 3), (12, 1), (12, 4), (7, 17), (12, 2), (3, 28), (10, 1), (5, 20),
       (4, 9), (11, 0), (2, 5), (6, 29), (12, 6), (9, 1), (8, 12)])
    (imports :=
      [(8, 0o134124410414213340331444130413314340133221110424143340143433210),
       (8, 0o211344420212142120441131140343332430344411430334413430142334310),
       (8, 0o434413140131442310134424310334141330143144310343444430112213410),
       (8, 0o114443310214343120243134120133344410133433310143413310433333440),
       (8, 0o331342430134334310343211330441334440311433430132321110444131340),
       (8, 0o433134340434113340432343340423114340113312210314133130433413140),
       (8, 0o433432440411343340134333110411341340321334130342431230143331410),
       (8, 0o423334440414313240121143110143334210134331410444113340143434410),
       (8, 0o133144410422314340441133240334412430134431310334114330144344310),
       (8, 0o332434430113444310241342120411443440413341140334431130144443310),
       (8, 0o314334330334244130131444310433334340131321310424443340134431210),
       (6, 0o431430040133400310431001340430043340100341310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o131412210434333340431331340141444310344131430412331440123344110),
       (8, 0o414341340111324110334344130412331340144434110131232410134434310),
       (8, 0o134234110413334340434314140413323340141334110434333440414131340),
       (8, 0o134134410443313340334444430113313310444334140314143430243434120)])
    (CycleCode.dead_cons dead337 <|
      CycleCode.dead_cons dead1265 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2247 <|
      CycleCode.dead_cons dead2266 <|
      CycleCode.dead_cons dead2287 <|
      CycleCode.dead_cons dead2289 <|
      CycleCode.dead_cons dead2413 <|
      CycleCode.dead_cons dead2438 <|
      CycleCode.dead_cons dead2462 <|
      CycleCode.dead_cons dead2501 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2544 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
