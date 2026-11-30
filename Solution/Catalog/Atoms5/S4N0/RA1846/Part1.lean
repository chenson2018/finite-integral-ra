/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1846.Base
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part0

/-!
# The refutation of $1846_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1846

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o412300040413000140210002120200033120, 0, 1, 4, 4, [0o00300035214, 0o10300135240], [0,
    1]⟩,
   ⟨5, 0o324400030244000220440004440100044410, 0, 1, 1, 3, [0o20100432051], [0]⟩,
   ⟨5, 0o423400040432000240320003330100042210, 0, 1, 4, 4, [0o30200103542, 0o40500543021], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (0, 3), (0, 6), (0, 7), (0, 8)])
    (imports :=
      [(6, 0o341230030441400440241001420210021420200341120),
       (6, 0o142220010344300430444002440110024410300234130),
       (6, 0o324440030244400220444004440110044410300444130),
       (6, 0o134330010244200320444004440110034410200324120),
       (6, 0o344140030442300440243004420210012420300433130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1846
