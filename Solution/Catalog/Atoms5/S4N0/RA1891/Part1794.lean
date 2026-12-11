/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1312
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1756
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1777
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1782
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1783
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1785
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1786
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1787
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1793
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1794
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1794. -/
def lemmas1794 : List CycleCode.ChunkLemma :=
  [⟨8, 0o141144410142124410312321430414312140134412110334234330144234310, 0, 1, 2, 4,
    [0x00154230187, 0x11505813274, 0x20608145327, 0x30225410837, 0x40431582047, 0x50321508347,
    0x60220135847, 0x70557840132, 0x81470581432, 0x91002417308], [0, 1, 0, 1, 2, 2, 3, 4, 5, 6, 7,
    7, 8, 8, 9]⟩,
   ⟨8, 0o431341340311133330114221110434231140331414330411324340433221140, 0, 1, 4, 3,
    [0xa0320318746, 0xb0030651728, 0xc0784713620, 0xd1112074683, 0xe0201263847, 0xf0007412638],
    [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o431314340313123330122321110134433210134112310334234330133244310, 0, 1, 2, 4,
    [0x100668137204, 0x111251304872, 0x121201345872, 0x130413287604, 0x140243160827,
    0x150164170283, 0x10608517423, 0x160513804572], [0, 1, 2, 3, 1, 0, 4, 3, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 1794 are well formed and occur in no representation. -/
theorem dead1794 : ∀ p ∈ lemmas1794.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1312.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1756.map (fun l => (l.n, l.code)),
       lemmas1777.map (fun l => (l.n, l.code)),
       lemmas1782.map (fun l => (l.n, l.code)),
       lemmas1783.map (fun l => (l.n, l.code)),
       lemmas1785.map (fun l => (l.n, l.code)),
       lemmas1786.map (fun l => (l.n, l.code)),
       lemmas1787.map (fun l => (l.n, l.code)),
       lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1793.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 10), (4, 29), (7, 25), (9, 7), (3, 19), (3, 20), (3, 21), (10, 0), (10, 1), (9, 21),
       (10, 3), (0, 29), (1, 12), (6, 29), (2, 7), (6, 20), (8, 0), (5, 5), (5, 4), (5, 31),
       (7, 28), (6, 30), (10, 4)])
    (imports :=
      [(8, 0o321231430143421210133141410434123340124343310441214240141414410),
       (8, 0o221343420141234210331221430443331340113421410313323130144233110),
       (8, 0o213243420423411140433343240341123330124443410113131210441414140),
       (8, 0o213311420332114130433413340143432310244113420411143440144144110),
       (8, 0o314144130343144130122344410123213210314412230344433130114424410),
       (8, 0o323111430314344230241343120243414420431131440411433340144441110),
       (8, 0o331211430142234310334441430144122310434124440321344330144414210),
       (8, 0o413231240114414110224433120344124230143344410331144430124313310),
       (8, 0o331311330221434320444121240323431430344144230311313430134244110),
       (7, 0o143144010313440430341303130131013410330441330204431320),
       (8, 0o134143110144323310323414430314314230144433110143244410113134410),
       (8, 0o111333210324314130334141230234134320143334310433114440124413310),
       (8, 0o413213440144132110134433410334424330131114310133344310142341310),
       (8, 0o331344430134144310424311340134434210133414310114434310244143120),
       (8, 0o413142340433341140133343310141413310243433420412431440131443110),
       (8, 0o324131430114433210431444140433314340133341310141343310243433420),
       (8, 0o123413110411322240343143130314141430131133110333214330412411340),
       (8, 0o422114240413334240311412130324413130214131220244344120124144410),
       (8, 0o133224410434334340121413310121424210142231210444341440144142410),
       (8, 0o334421430113341310311334130122243110431231240311432330441321140),
       (8, 0o141423110334113430214341320311444130233214120323131330113443210),
       (8, 0o124312310414321240413434140312334130324133130312242230131334110),
       (8, 0o341434330441231440221331420423341240113321210324333130131333210)])
    (CycleCode.dead_cons dead1312 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1756 <|
      CycleCode.dead_cons dead1777 <|
      CycleCode.dead_cons dead1782 <|
      CycleCode.dead_cons dead1783 <|
      CycleCode.dead_cons dead1785 <|
      CycleCode.dead_cons dead1786 <|
      CycleCode.dead_cons dead1787 <|
      CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1793 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
