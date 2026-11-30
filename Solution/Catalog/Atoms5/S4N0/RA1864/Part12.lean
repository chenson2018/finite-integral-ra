/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1864.Base
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part11

/-!
# The refutation of $1864_{3013}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1864

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211100020113000110310001130200013120, 0, 1, 3, 3, [0o00200103524, 0o10300005402,
    0o10300005204], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(6, 0o213310020331100130412003340210031120100112110), (4, 0o432000040110000310100002110)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1864
