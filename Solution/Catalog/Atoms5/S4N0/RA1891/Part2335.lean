/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1349
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1377
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1404
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1516
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1667
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1759
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1817
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1885
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1934
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2109
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2225
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2297
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2335
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2335. -/
def lemmas2335 : List CycleCode.ChunkLemma :=
  [⟨8, 0o412131340344314130131242410134314310433331340141124310134433410, 0, 1, 4, 4,
    [0x00782163054, 0x10104652183, 0x20102564183, 0x30100016084, 0x40426381054, 0x51010743628,
    0x61143716082, 0x70012045368, 0x80782034516, 0x91316038245, 0xa0002456138, 0x30300068143,
    0xb1343258016, 0xc1040625138], [0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
    13]⟩,
   ⟨8, 0o212323220441333140343142430311431430143233110243311420123443410, 0, 1, 4, 4,
    [0x70014032658, 0x30200051863, 0xd0550874163, 0x80784063215, 0xb1336428015, 0x30100015083,
    0x00784156023, 0x10103524186, 0xe0201574863, 0x91315068432, 0xa0004325168], [0, 1, 2, 3, 4, 4,
    5, 6, 7, 7, 8, 9, 2, 10]⟩]

/-- The networks of the lemmas of part 2335 are well formed and occur in no representation. -/
theorem dead2335 : ∀ p ∈ lemmas2335.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1349.map (fun l => (l.n, l.code)),
       lemmas1377.map (fun l => (l.n, l.code)),
       lemmas1404.map (fun l => (l.n, l.code)),
       lemmas1516.map (fun l => (l.n, l.code)),
       lemmas1667.map (fun l => (l.n, l.code)),
       lemmas1759.map (fun l => (l.n, l.code)),
       lemmas1817.map (fun l => (l.n, l.code)),
       lemmas1885.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1934.map (fun l => (l.n, l.code)),
       lemmas2108.map (fun l => (l.n, l.code)),
       lemmas2109.map (fun l => (l.n, l.code)),
       lemmas2225.map (fun l => (l.n, l.code)),
       lemmas2226.map (fun l => (l.n, l.code)),
       lemmas2297.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 17), (6, 16), (5, 18), (8, 5), (7, 10), (11, 2), (10, 29), (14, 18), (13, 16), (4, 21),
       (9, 6), (12, 4), (0, 14), (3, 22), (1, 16)])
    (imports :=
      [(8, 0o141142310134413410131241310443414340331441430432123340133441310),
       (8, 0o344414330413431440331344130122343310114141210434332140131434310),
       (8, 0o444314340133114410312234330411433140411112140434121140334341330),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o341141330411434440333311130442311340124443410431332240134134310),
       (8, 0o113411310444333140213413420134444110334133330441344340133144410),
       (8, 0o123344410143443210134443410113133310344444130334443430143414310),
       (8, 0o114231410431432140343444330114321410331343130411344340142431110),
       (8, 0o241314320443113440334141430133433310144114310234113420133444310),
       (8, 0o114313210331434130433434340131431310242143320413341440124342110),
       (8, 0o434413440313142330144134110323243430143114210343413430142323410),
       (8, 0o141443310343443430123141410132443210334443330133412310133444310),
       (8, 0o434131140333143330441314340113413410242311120431433440413142340),
       (8, 0o431314440424133340124131210232334220143114310344312430143333410),
       (8, 0o142443310131434410133442310212341320143443110333342430134433310)])
    (CycleCode.dead_cons dead1349 <|
      CycleCode.dead_cons dead1377 <|
      CycleCode.dead_cons dead1404 <|
      CycleCode.dead_cons dead1516 <|
      CycleCode.dead_cons dead1667 <|
      CycleCode.dead_cons dead1759 <|
      CycleCode.dead_cons dead1817 <|
      CycleCode.dead_cons dead1885 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1934 <|
      CycleCode.dead_cons dead2108 <|
      CycleCode.dead_cons dead2109 <|
      CycleCode.dead_cons dead2225 <|
      CycleCode.dead_cons dead2226 <|
      CycleCode.dead_cons dead2297 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
