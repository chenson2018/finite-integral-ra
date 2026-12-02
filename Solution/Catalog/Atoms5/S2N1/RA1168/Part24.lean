/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1168.Base
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part22

/-!
# The refutation of $1168_{1316}$, part 24
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1168

open Cslib.RelationAlgebra

/-- The lemmas of part 24. -/
def lemmas24 : List CycleCode.ChunkLemma :=
  [⟨6, 0o412330030242100120323002340210042220400414130, 0, 1, 2, 2, [0o00100003164,
    0o00000003146], [0, 0, 1, 1]⟩,
   ⟨5, 0o212100020423000130420002230400014230, 0, 1, 2, 2, [0o00100003154, 0o00000003145,
    0o10400053024], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 24 are well formed and occur in no representation. -/
theorem dead24 : ∀ p ∈ lemmas24.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas21.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 1)])
    (imports :=
      [(4, 0o222000020220000220400002230), (5, 0o324400040342000240210003320100032110)])
    (CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1168
