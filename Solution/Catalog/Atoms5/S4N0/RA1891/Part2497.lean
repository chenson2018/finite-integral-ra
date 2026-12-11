/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2442
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2496

/-!
# The refutation of $1891_{3013}$, part 2497
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2497. -/
def lemmas2497 : List CycleCode.ChunkLemma :=
  [⟨6, 0o134430010434300340431004340310044330300331130, 0, 1, 1, 2, [0o00303456210,
    0o00302546310, 0o10100325461, 0o20405462310, 0o20404563210, 0o31500652304], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 2497 are well formed and occur in no representation. -/
theorem dead2497 : ∀ p ∈ lemmas2497.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2442.map (fun l => (l.n, l.code)),
       lemmas2466.map (fun l => (l.n, l.code)),
       lemmas2496.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 30), (2, 3), (3, 0), (0, 0)])
    (imports :=
      [(7, 0o432431040113430310244302120221043420310344230301331130),
       (7, 0o113313010434230140432303340124034310240122220203334420),
       (7, 0o144343010134430410332104330431034340310442330303311130),
       (6, 0o344130030344100430314004430130014110400314340)])
    (CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2442 <|
      CycleCode.dead_cons dead2466 <|
      CycleCode.dead_cons dead2496 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
