/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1168.Base
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part7

/-!
# The refutation of $1168_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1168

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o223320020314300240423004130420043230200244220, 0, 1, 2, 2, [0o00606321450], [0]⟩,
   ⟨5, 0o422400030223000220310002240200034120, 0, 1, 2, 2, [0o10300035241, 0o21300235041], [0,
    1]⟩,
   ⟨7, 0o412224030322410140314202240223022120310233240203124120, 0, 1, 2, 2, [0o30504763520,
    0o40504763520], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3)])
    (imports :=
      [(7, 0o222132020424230230414202230342013140230423320202422420),
       (6, 0o421320030223200220322001240230044220200222420),
       (6, 0o231240020244200420232001320420023430200322220),
       (7, 0o313412040431120130242404420223031320210112220102234110),
       (7, 0o313412040434120130242404420223033320210112220102234110)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1168
