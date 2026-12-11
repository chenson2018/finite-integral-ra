/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part729
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part866
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part982
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part983
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1361
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1551
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1586
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1600
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1645
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1645. -/
def lemmas1645 : List CycleCode.ChunkLemma :=
  [⟨8, 0o124123410344342230144324410343114430114234410323433130142214210, 0, 1, 4, 4,
    [0x01608153467, 0x10145261083], [0, 1]⟩,
   ⟨8, 0o331413430111343310344131130343441430143134410313413430443343140, 0, 1, 3, 3,
    [0x21201563872], [0]⟩,
   ⟨8, 0o443234340312414430314333130244422120142344410314134430134342110, 0, 1, 4, 3,
    [0x30373248501, 0x40464385201, 0x51156203187, 0x60156210387, 0x70648237501], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 1645 are well formed and occur in no representation. -/
theorem dead1645 : ∀ p ∈ lemmas1645.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas729.map (fun l => (l.n, l.code)),
       lemmas866.map (fun l => (l.n, l.code)),
       lemmas982.map (fun l => (l.n, l.code)),
       lemmas983.map (fun l => (l.n, l.code)),
       lemmas1361.map (fun l => (l.n, l.code)),
       lemmas1551.map (fun l => (l.n, l.code)),
       lemmas1586.map (fun l => (l.n, l.code)),
       lemmas1600.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 27), (4, 1), (7, 16), (6, 15), (2, 26), (1, 13), (3, 19), (0, 27)])
    (imports :=
      [(7, 0o312414030414340140314202130431044140330134330104421310),
       (8, 0o144314310433214440332114330421433340141122210444111440334141430),
       (8, 0o344443130133444410131434310134443310131441310333444330114341310),
       (8, 0o233143420124124310414133240134414110143414310333214430144343310),
       (8, 0o122344110213444220411242140114333110433441140134424310114433310),
       (8, 0o434141340332123330114244310213412120332414130431223340133442310),
       (8, 0o343311430414224440311433130143434110243121420421243440144343210),
       (8, 0o142334410444143440134132410212434320434314140334412330143344310)])
    (CycleCode.dead_cons dead729 <|
      CycleCode.dead_cons dead866 <|
      CycleCode.dead_cons dead982 <|
      CycleCode.dead_cons dead983 <|
      CycleCode.dead_cons dead1361 <|
      CycleCode.dead_cons dead1551 <|
      CycleCode.dead_cons dead1586 <|
      CycleCode.dead_cons dead1600 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
