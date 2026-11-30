/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1848.Base
public import Solution.Catalog.Atoms5.S4N0.RA1848.Part0

/-!
# The refutation of $1848_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1848

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o434200040432000340320004330100022210, 0, 1, 4, 4, [0o00200013542, 0o10500543120], [0,
    1]⟩,
   ⟨5, 0o431300040321000330210001220100031110, 0, 1, 4, 4, [0o20100432150], [0]⟩,
   ⟨5, 0o321300030231000220310001330100031110, 0, 1, 4, 4, [0o30500532041], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 11), (0, 12), (0, 22), (0, 45)])
    (imports :=
      [(6, 0o124220010344300230444004440110024410300234130),
       (6, 0o244140020443200440342004430310013430200422120),
       (6, 0o431330040324100330241001220410034440400311140),
       (6, 0o444440040213300420123004110310043230100433110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1848
