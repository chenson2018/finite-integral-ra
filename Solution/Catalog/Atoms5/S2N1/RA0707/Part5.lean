/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0707.Base
public import Solution.Catalog.Atoms5.S2N1.RA0707.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0707.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0707.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0707.Part4

/-!
# The refutation of $707_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA707

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨5, 0o232100020113000410420002130100014210, 0, 1, 3, 3, [0o00500541032, 0o10300215034,
    0o20300405231, 0o30300045231], [0, 1, 2, 3]⟩,
   ⟨5, 0o211300020123000110410001230100044110, 0, 1, 3, 3, [0o40500540213, 0o50500540213], [0,
    1]⟩,
   ⟨5, 0o113300010441000130210004320200041120, 0, 1, 1, 3, [0o60300235041, 0o70300415320,
    0o100200431520], [0, 1, 2]⟩,
   ⟨5, 0o342100040441000330310002340200011120, 0, 1, 1, 1, [0o110000041325, 0o121200312540,
    0o120200213540], [0, 1, 2]⟩,
   ⟨5, 0o444200030322000340410003230100022110, 0, 1, 3, 3, [0o130500514203, 0o140500514230,
    0o150500513240, 0o160500513240], [0, 1, 2, 3]⟩,
   ⟨5, 0o424200030342000240410003330100022110, 0, 1, 3, 3, [0o170200043502, 0o200300415230], [0,
    1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 4), (0, 7), (3, 1), (3, 2), (3, 3), (0, 5), (3, 9), (1, 13), (3, 10), (3, 12), (3, 13),
       (3, 14), (1, 21), (3, 15), (3, 16), (2, 0), (1, 25)])
    (imports :=
      [(6, 0o134410010212300420113003110420032130100144210),
       (6, 0o412140030411200130442002130410011330200322120),
       (6, 0o113220010324100140413004230140023110100214310),
       (6, 0o132410010432200430413002430140032110100124310),
       (6, 0o143310010311200340114004110410041130200123120),
       (6, 0o443310030311200340114004110410041130200123120),
       (6, 0o321120040411400230123001110420011230300234240),
       (6, 0o321130040432200230431001430410012430100421110),
       (6, 0o132130010444100430422002330310013240100412110),
       (6, 0o121110010234200220341001440420013330200121220),
       (6, 0o334310040312200440341003140310042340100121110),
       (6, 0o311410040331200140424001430140031210200123320),
       (6, 0o341140040332100340442001430410012330200312120),
       (6, 0o321140040233100220332001440310014440200312120),
       (6, 0o323140040233100220332004440310014440200312120),
       (5, 0o412200030123000110410002230100024110),
       (6, 0o432420030433100430114002410410034130200213120)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA707
