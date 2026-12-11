/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part39
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part989
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1268
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1931
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1942
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1991
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2222
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2349
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2529
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2530
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2530. -/
def lemmas2530 : List CycleCode.ChunkLemma :=
  [⟨8, 0o133144110114434310413413140343114130342443430334343430114112310, 0, 1, 3, 2,
    [0x00045371208, 0x10100657082, 0x20173214580, 0x31100005482, 0x41047213508, 0x51126715480],
    [0, 1, 2, 2, 3, 3, 4, 3, 5, 5]⟩,
   ⟨8, 0o332144230121343310143322210414311440434433140124434310123234210, 0, 1, 3, 3,
    [0x61342768130, 0x31400084310, 0x10200367812, 0x70400182437, 0x81101623587], [0, 1, 2, 3, 4,
    3]⟩,
   ⟨8, 0o324413330343144230141134410133143410344111330413413440134314110, 0, 1, 3, 2,
    [0x90527863410, 0xa0267243810, 0xb0423781465, 0xc0628476310, 0xd0678364210, 0xe0678436210,
    0xf1434786210, 0x101204317862, 0x111638164527, 0x120463480172, 0x10500867243, 0x130143620187],
    [0, 1, 2, 0, 1, 0, 1, 3, 4, 5, 4, 4, 5, 6, 7, 6, 6, 7, 8, 9, 10, 11, 10]⟩]

/-- The networks of the lemmas of part 2530 are well formed and occur in no representation. -/
theorem dead2530 : ∀ p ∈ lemmas2530.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas39.map (fun l => (l.n, l.code)),
       lemmas989.map (fun l => (l.n, l.code)),
       lemmas1220.map (fun l => (l.n, l.code)),
       lemmas1268.map (fun l => (l.n, l.code)),
       lemmas1522.map (fun l => (l.n, l.code)),
       lemmas1588.map (fun l => (l.n, l.code)),
       lemmas1658.map (fun l => (l.n, l.code)),
       lemmas1931.map (fun l => (l.n, l.code)),
       lemmas1942.map (fun l => (l.n, l.code)),
       lemmas1991.map (fun l => (l.n, l.code)),
       lemmas2220.map (fun l => (l.n, l.code)),
       lemmas2222.map (fun l => (l.n, l.code)),
       lemmas2349.map (fun l => (l.n, l.code)),
       lemmas2388.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2529.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 9), (15, 0), (4, 10), (14, 0), (4, 11), (4, 12), (2, 15), (6, 7), (0, 27), (3, 2),
       (12, 15), (1, 17), (10, 11), (3, 3), (11, 1), (5, 19), (9, 15), (8, 24), (7, 20), (13, 1)])
    (imports :=
      [(8, 0o433341140134312310143213310441234440312433430311121130312122130),
       (6, 0o114340010314300130144004110330034430100434310),
       (8, 0o144332110343112430343134430342133430421313440212112220312311130),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o434431240331412330444414340331241430122344310121141210422122240),
       (8, 0o334432430141113310344214430342141430321314430212122220443111140),
       (8, 0o122133410342132230413122440131412110434313340413311340342244130),
       (7, 0o132342010314340330314302130144034110420434440102434210),
       (8, 0o142324210314443430411342140344334130331241430244434320123431410),
       (8, 0o121334110134433210112231310344434130144342410314324430113344110),
       (8, 0o314314430144233110332414430123134310144122210234343420143114310),
       (8, 0o312431130414134140134322110224144320341314230411334440314211130),
       (8, 0o231134120214123320441311140343314430344311430444233440113134410),
       (8, 0o143413310113223410313443130414443140331123130413244340133441110),
       (8, 0o144313310314223430143314110334434430144123310413234440133144110),
       (8, 0o131443310343441330141441410132443410133441310313442330131443110),
       (8, 0o131443110143434310331441430423343340141441210333343430114431310),
       (8, 0o334134330211231320341344130341411430143321410124331410131443210),
       (8, 0o341443130144443410113431410322444130131443210343442330113341410),
       (8, 0o143133410334444430144433310144114410133344410233444320144313310)])
    (CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead989 <|
      CycleCode.dead_cons dead1220 <|
      CycleCode.dead_cons dead1268 <|
      CycleCode.dead_cons dead1522 <|
      CycleCode.dead_cons dead1588 <|
      CycleCode.dead_cons dead1658 <|
      CycleCode.dead_cons dead1931 <|
      CycleCode.dead_cons dead1942 <|
      CycleCode.dead_cons dead1991 <|
      CycleCode.dead_cons dead2220 <|
      CycleCode.dead_cons dead2222 <|
      CycleCode.dead_cons dead2349 <|
      CycleCode.dead_cons dead2388 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2529 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
