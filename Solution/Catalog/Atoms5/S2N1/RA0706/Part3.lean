/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0706.Base
public import Solution.Catalog.Atoms5.S2N1.RA0706.Part2

/-!
# The refutation of $706_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA706

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o333300040233000420330004440400044430, 0, 1, 2, 3, [0o00400053241, 0o00400052341,
    0o10500503241], [0, 1, 2]⟩,
   ⟨5, 0o424300030333000240430003430400044430, 0, 1, 1, 4, [0o20400054213], [0]⟩,
   ⟨5, 0o444400030233000320330003440400034430, 0, 1, 2, 3, [0o30400053241, 0o30400052341,
    0o40500503241], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 4), (0, 5)])
    (imports :=
      [(6, 0o244430020424300330243003220430033330300444440),
       (6, 0o244430020444300330243003320430033330300444440),
       (6, 0o144340010334300340244003420440043330400343330),
       (6, 0o244330020423300330233003220330044440400444430),
       (6, 0o244330020443300330233003320330044440400444430)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA706
