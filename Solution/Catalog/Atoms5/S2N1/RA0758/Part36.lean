/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part35

/-!
# The refutation of $758_{1316}$, part 36
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 36. -/
def lemmas36 : List CycleCode.ChunkLemma :=
  [⟨5, 0o334100040234000420340003440100013310, 0, 1, 2, 2, [0o00200213540, 0o00200312540], [0,
    1]⟩]

/-- The networks of the lemmas of part 36 are well formed and occur in no representation. -/
theorem dead36 : ∀ p ∈ lemmas36.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas35.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 7)])
    (imports :=
      [(6, 0o321440040423100230244001220220034320100313210)])
    (CycleCode.dead_cons dead35 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
