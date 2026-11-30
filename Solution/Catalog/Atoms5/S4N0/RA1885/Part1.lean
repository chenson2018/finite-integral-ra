/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1885.Base
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part0

/-!
# The refutation of $1885_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1885

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o424200040134000210430004340400024340, 0, 1, 4, 4, [0o00100214350, 0o10100304251], [0,
    1]⟩,
   ⟨5, 0o313400030443000140430003440100043310, 0, 1, 3, 3, [0o20200210543, 0o30200012534], [0,
    1]⟩,
   ⟨5, 0o212300020443000140210002420300033130, 0, 1, 4, 4, [0o40500540231, 0o50500540231], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 4), (0, 5), (0, 16), (0, 17), (0, 20), (0, 21)])
    (imports :=
      [(6, 0o421330040434400240422001340440034240400342440),
       (6, 0o441330040234400420244001320440034440400344440),
       (6, 0o431140040133400310343001330410013440300443130),
       (6, 0o133340010434300340441003340410034440300431130),
       (6, 0o142440010312200430133002110420042340400423240),
       (6, 0o442440040312200430133002110420042340400423240)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1885
