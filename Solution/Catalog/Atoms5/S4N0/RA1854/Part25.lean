/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part24

/-!
# The refutation of $1854_{3013}$, part 25
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 25. -/
def lemmas25 : List CycleCode.ChunkLemma :=
  [⟨4, 0o321000030210000220100001110, 0, 1, 3, 3, [0o00100031042, 0o10300004231, 0o20100023140,
    0o10300004321, 0o30300004321, 0o40300004321, 0o20100032140, 0o40300004231], [0, 1, 2, 3, 4, 5,
    6, 7]⟩]

/-- The networks of the lemmas of part 25 are well formed and occur in no representation. -/
theorem dead25 : ∀ p ∈ lemmas25.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)])
    (imports :=
      [(5, 0o211300020132000110310001330100032110), (5, 0o311100030123000110320001230200013220),
       (5, 0o321100030231000220310001330300011130), (5, 0o311100030223000120320001230200013220),
       (5, 0o311100030323000130320001230200013220)])
    (CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
