/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1802.Base
public import Solution.Catalog.Atoms5.S4N0.RA1802.Part6

/-!
# The refutation of $1802_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1802

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o114400010143000110330004430100043310, 0, 1, 2, 3, [0o00000321045, 0o10000143205], [0,
    1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2)])
    (imports :=
      [(6, 0o143110010331100430143003310420011440100113210),
       (6, 0o443130040114400410133003110320014330200343220)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1802
