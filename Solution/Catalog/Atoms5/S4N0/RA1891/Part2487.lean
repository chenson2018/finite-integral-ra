/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part902
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1253
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1585
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1629
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1833
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1849
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2247
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2472
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2473
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2486
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2487
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2487. -/
def lemmas2487 : List CycleCode.ChunkLemma :=
  [⟨8, 0o141334410143431410143331410133133410413343340444333140241313420, 0, 1, 2, 4,
    [0x01145037681, 0x10053740618, 0x21781674523, 0x30047053628, 0x40175362081, 0x50342138765,
    0x61221364875, 0x70061547028, 0x80137564081, 0x91021036758, 0xa0060574328, 0xb0136517482,
    0xc1134560182, 0xd0114536782, 0xe0212357806, 0xf1272315806, 0x100638257160], [0, 1, 2, 3, 4,
    5, 6, 7, 4, 8, 9, 10, 9, 11, 12, 13, 14, 15, 16]⟩]

/-- The networks of the lemmas of part 2487 are well formed and occur in no representation. -/
theorem dead2487 : ∀ p ∈ lemmas2487.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas902.map (fun l => (l.n, l.code)),
       lemmas1253.map (fun l => (l.n, l.code)),
       lemmas1585.map (fun l => (l.n, l.code)),
       lemmas1629.map (fun l => (l.n, l.code)),
       lemmas1833.map (fun l => (l.n, l.code)),
       lemmas1849.map (fun l => (l.n, l.code)),
       lemmas2247.map (fun l => (l.n, l.code)),
       lemmas2451.map (fun l => (l.n, l.code)),
       lemmas2458.map (fun l => (l.n, l.code)),
       lemmas2472.map (fun l => (l.n, l.code)),
       lemmas2473.map (fun l => (l.n, l.code)),
       lemmas2486.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 20), (0, 21), (9, 18), (2, 29), (10, 8), (8, 4), (3, 8), (0, 22), (0, 23), (4, 6),
       (7, 19), (6, 10), (5, 9), (1, 15), (11, 0), (11, 1), (11, 2)])
    (imports :=
      [(8, 0o111134410433114140431221340441113340113311410444121140344213430),
       (8, 0o441313140313311430141421110143333410122131410333143230411232340),
       (8, 0o331411130434431340131341310134444310141141310431334440311441330),
       (8, 0o111143310443132140331421430413113340341411130443343440132211410),
       (8, 0o431341440413333340343111130413333440414433140221313120443134240),
       (8, 0o331314130441343340144331410133431410143134310144433410113343410),
       (8, 0o333414430144334310411433440341144130311131430114341110344311130),
       (8, 0o314114330334244130143314310113414410432123140424433340134142210),
       (8, 0o343132130411414440113133110413311140133343110222113320414333240),
       (8, 0o333344130214343320413423140443234140114433410324443130113224210),
       (8, 0o111434310341342130414311440133141110134334310424433340132114210),
       (8, 0o341313430131444410341131330434431440113141310333414130144343310),
       (8, 0o134414310131444310144144310143341410223144420334413230134433310),
       (8, 0o331344430114133310414331140333434130144414310134333410143344310),
       (8, 0o413442340433244140431333340413143340141421110242433420134311410),
       (8, 0o443323140334233430131443310432434340141221310233342420113441310),
       (8, 0o144313310231442420334444330431331340414144340323441130132434210)])
    (CycleCode.dead_cons dead902 <|
      CycleCode.dead_cons dead1253 <|
      CycleCode.dead_cons dead1585 <|
      CycleCode.dead_cons dead1629 <|
      CycleCode.dead_cons dead1833 <|
      CycleCode.dead_cons dead1849 <|
      CycleCode.dead_cons dead2247 <|
      CycleCode.dead_cons dead2451 <|
      CycleCode.dead_cons dead2458 <|
      CycleCode.dead_cons dead2472 <|
      CycleCode.dead_cons dead2473 <|
      CycleCode.dead_cons dead2486 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
