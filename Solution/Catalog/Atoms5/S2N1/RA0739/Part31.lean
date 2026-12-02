/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part17
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part19
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part22
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part25
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part28
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part30

/-!
# The refutation of $739_{1316}$, part 31
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 31. -/
def lemmas31 : List CycleCode.ChunkLemma :=
  [⟨5, 0o213100020113000110440004130100014310, 0, 1, 3, 3, [0o00400451023, 0o10100041253,
    0o20400253041, 0o30300345120, 0o40400253014, 0o50200042531, 0o60400054231, 0o70400253014,
    0o100400352401, 0o110300025014, 0o120400250314, 0o130400253041], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 11, 9]⟩]

/-- The networks of the lemmas of part 31 are well formed and occur in no representation. -/
theorem dead31 : ∀ p ∈ lemmas31.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 4), (6, 0), (0, 22), (4, 5), (0, 23), (3, 8), (2, 8), (8, 5), (7, 4), (1, 0), (0, 6),
       (5, 11)])
    (imports :=
      [(6, 0o131120010344100440131001310340013440100211310),
       (5, 0o312200040341000140310002340100021110),
       (6, 0o314140040144300110321003340110013210300341140),
       (6, 0o211130020431100130344001440310011340400413130),
       (6, 0o314410040443100130312003340110034110400112130),
       (6, 0o133410010122300410314004240430032130100143410),
       (6, 0o313410040444300130123004310140033210100144310),
       (6, 0o414410030143100110312003340110034110400112130),
       (6, 0o112310010324300140144002210130043310100143410),
       (5, 0o444100030434000330110003410400013130),
       (6, 0o441410030443100330411001330120034110400111230),
       (6, 0o414140030442300130321003340110012210300341140)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
