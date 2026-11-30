/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0439.Base
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part12

/-!
# The refutation of $439_{1316}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA439

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨5, 0o122100010242000220410002330200012120, 0, 1, 4, 3, [0o00200213504, 0o10200213504,
    0o20200312540], [0, 1, 2]⟩,
   ⟨5, 0o211400020241000120410001330200031120, 0, 1, 4, 3, [0o30400351042], [0]⟩,
   ⟨5, 0o221400020142000210410001330200032120, 0, 1, 4, 3, [0o40400351042], [0]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (0, 3), (0, 4), (0, 5), (0, 23)])
    (imports :=
      [(6, 0o424120030342200240421003330310012240100221110),
       (6, 0o424120030342200240421003330320012240100221210),
       (6, 0o424120030342200240421003330330012240100221410),
       (6, 0o441220030333300340213001420310024140100244110),
       (6, 0o442210030333300340213002420310024140200144120)])
    (CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA439
