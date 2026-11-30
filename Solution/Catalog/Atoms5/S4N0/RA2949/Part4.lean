/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2949.Base
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part3

/-!
# The refutation of $2949_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2949

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o414200040431000140440004340100021410, 0, 1, 3, 4, [0o00300045132, 0o10100142053,
    0o20500542130, 0o30400054312, 0o40400054312, 0o50100142053, 0o60400054123, 0o70300005342,
    0o40400052314, 0o100400054312, 0o110100342051], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
   ⟨5, 0o431400040124000310420001240300044230, 0, 1, 4, 4, [0o120300025314, 0o130500541032], [0,
    1]⟩,
   ⟨5, 0o344200030441000440310004430100021110, 0, 1, 4, 3, [0o140400153420, 0o150100043152,
    0o160400153420, 0o170100043152], [0, 1, 2, 3]⟩,
   ⟨5, 0o213400020341000130240003420100041410, 0, 1, 4, 4, [0o200000014325], [0]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (2, 1), (2, 2), (0, 3), (0, 4), (2, 0), (0, 5), (1, 0), (0, 6), (2, 3), (2, 7),
       (2, 8), (2, 17), (2, 18), (2, 19), (2, 20), (2, 45)])
    (imports :=
      [(5, 0o344100030411000440340004130400011440),
       (6, 0o441430040124400410414001240310044130100344110),
       (6, 0o314230030144200110444004440310024430100324110),
       (5, 0o344100030441000440340004430400011440), (5, 0o444100040441000440340004430400011440),
       (6, 0o441430040121400410444001240310041430100344110),
       (5, 0o344100030414000440430004140400014340), (4, 0o144000010440000440100004410),
       (5, 0o344400030441000440340004430400041440),
       (6, 0o441430040124400410444001240310044430400344140),
       (6, 0o244340020114300410341004130240034420100431410),
       (6, 0o444310040144300410324004430420034240100134210),
       (6, 0o344310030112400410341004130420032440100141210),
       (6, 0o211410020342400130414001440330042130200144320),
       (6, 0o344310030212400420341004130420032440100141210),
       (6, 0o211410020342400130424001440330042230200144320),
       (6, 0o141440010342400430214001420310042130100444110)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2949
