/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1018.Base
public import Solution.Catalog.Atoms5.S2N1.RA1018.Part3

/-!
# The refutation of $1018_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1018

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o341000040110000310100001110, 0, 1, 4, 4, [0o00200020431, 0o10100032140], [0, 1]⟩,
   ⟨4, 0o411000030110000110100001110, 0, 1, 2, 3, [0o20200021430, 0o30200032410, 0o40200032410],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)])
    (imports :=
      [(5, 0o114100010411000130240003120400011330), (5, 0o343100040121000310310004240300011140),
       (5, 0o113100010411000130120004110100011210), (5, 0o431100030111000410320001140100011210),
       (5, 0o431100030311000440320001140100011210)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1018
