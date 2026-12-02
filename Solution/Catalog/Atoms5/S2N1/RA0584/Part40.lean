/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part12
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part39

/-!
# The refutation of $584_{1316}$, part 40
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 40. -/
def lemmas40 : List CycleCode.ChunkLemma :=
  [⟨6, 0o144430010424300330143003210430033330100444410, 0, 1, 2, 2, [0o00004532016,
    0o01002354106, 0o10000004206], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 40 are well formed and occur in no representation. -/
theorem dead40 : ∀ p ∈ lemmas40.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas12.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 0)])
    (imports :=
      [(7, 0o142342010443420330134102310341044440120333310202211220),
       (4, 0o232000020320000440200002220)])
    (CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
