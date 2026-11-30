/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1018.Base
public import Solution.Catalog.Atoms5.S2N1.RA1018.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1018.Part2

/-!
# The refutation of $1018_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1018

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o114100010411000130240003120400011330, 0, 1, 4, 2, [0o00100210453, 0o10000104325,
    0o10000203415], [0, 1, 2]⟩,
   ⟨5, 0o343100040121000310310004240300011140, 0, 1, 4, 3, [0o20100041052, 0o30100012054], [0,
    1]⟩,
   ⟨5, 0o113100010411000130120004110100011210, 0, 1, 2, 3, [0o40000041325, 0o50000014325,
    0o60000014325], [0, 1, 2]⟩,
   ⟨5, 0o431100030111000410320001140100011210, 0, 1, 2, 4, [0o70200412530, 0o100300425031,
    0o110100014352], [0, 1, 2]⟩,
   ⟨5, 0o431100030311000440320001140100011210, 0, 1, 2, 4, [0o61100034152, 0o111000013425,
    0o120000043125], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 2), (0, 5), (0, 0), (0, 1), (1, 2), (1, 3), (1, 4), (0, 8), (0, 10)])
    (imports :=
      [(6, 0o241230020432100330141001410110022310100411110),
       (6, 0o431220030113400410113001110410024130200234120),
       (5, 0o313400040344000140410004330200033120), (5, 0o434400030133000410410003430200034120),
       (5, 0o311300040114000110410001130200043120), (5, 0o411400030114000110410001130200033120),
       (6, 0o111220010411400130114001110430021130200233420),
       (6, 0o131410010431100430212001420120031110100112210),
       (6, 0o311410040221300120234001220110031410100143110),
       (5, 0o113400010443000130410004330200034120), (5, 0o413400030134000110430004430200033420)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1018
