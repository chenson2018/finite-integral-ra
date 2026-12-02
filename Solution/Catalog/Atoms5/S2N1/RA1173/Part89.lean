/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part87
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part88

/-!
# The refutation of $1173_{1316}$, part 89
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 89. -/
def lemmas89 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000030210000220100001110, 0, 1, 1, 3, [0o00200001432, 0o10000001234, 0o20100003241],
    [0, 1, 2]⟩,
   ⟨4, 0o241000020310000340100001110, 0, 1, 1, 2, [0o10300004213, 0o10200003421, 0o30300024031],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 89 are well formed and occur in no representation. -/
theorem dead89 : ∀ p ∈ lemmas89.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas87.map (fun l => (l.n, l.code)),
       lemmas88.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 5), (0, 6)])
    (imports :=
      [(5, 0o111100010422000130220001220400012230), (5, 0o111100010224000120320001240300013240),
       (5, 0o111100010432000130320001440300012240), (5, 0o412300030142000110110002310400042130)])
    (CycleCode.dead_cons dead87 <|
      CycleCode.dead_cons dead88 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
