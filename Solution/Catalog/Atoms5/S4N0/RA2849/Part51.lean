/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part43
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part50

/-!
# The refutation of $2849_{3013}$, part 51
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 51. -/
def lemmas51 : List CycleCode.ChunkLemma :=
  [⟨4, 0o333000030330000330300003330, 0, 1, 1, 3, [0o00300034210, 0o10000031204, 0o10000021304,
    0o20100032140], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 51 are well formed and occur in no representation. -/
theorem dead51 : ∀ p ∈ lemmas51.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas50.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (2, 0), (0, 2)])
    (imports :=
      [(5, 0o233300020231000320330003330300031330), (5, 0o333300030333000330320003330100033210),
       (5, 0o333300030333000330330003330100033310)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead50 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
