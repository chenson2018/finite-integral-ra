/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1226.Base
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part4

/-!
# The refutation of $1226_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1226

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨5, 0o114100010141000110410003330200011120, 0, 1, 3, 1, [0o00500543210, 0o10300435210], [0,
    1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 7), (0, 8)])
    (imports :=
      [(6, 0o111140010114100110141001110410013330200311120),
       (6, 0o121410010214100220214001120410033130200113120)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1226
