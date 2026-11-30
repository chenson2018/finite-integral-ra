/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part21

/-!
# The refutation of $1019_{1316}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211200020112000110210001120400022130, 0, 1, 3, 4, [0o00000204315, 0o10500541302], [0,
    1]⟩,
   ⟨5, 0o114200010211000120110003110400021130, 0, 1, 1, 4, [0o11100134250, 0o20400453210,
    0o30200002510], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 4), (0, 0)])
    (imports :=
      [(6, 0o111210010223300120214001220140024110300143340),
       (6, 0o141430010122100310142001210210032320100412110),
       (6, 0o411420030224100120211001220110033110400211130), (4, 0o411000030410000130400001130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
