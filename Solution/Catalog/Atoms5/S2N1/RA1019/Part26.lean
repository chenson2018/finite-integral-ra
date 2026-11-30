/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part22
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part25

/-!
# The refutation of $1019_{1316}$, part 26
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 26. -/
def lemmas26 : List CycleCode.ChunkLemma :=
  [⟨4, 0o211000020110000110200001120, 0, 1, 1, 3, [0o00000032014, 0o10400043210], [0, 1]⟩]

/-- The networks of the lemmas of part 26 are well formed and occur in no representation. -/
theorem dead26 : ∀ p ∈ lemmas26.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas22.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0)])
    (imports :=
      [(5, 0o211200020112000110210001120400022130), (5, 0o443100030211000320110004110200011120)])
    (CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
