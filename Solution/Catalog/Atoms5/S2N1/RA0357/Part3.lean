/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0357.Base
public import Solution.Catalog.Atoms5.S2N1.RA0357.Part2

/-!
# The refutation of $357_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA357

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o433440030122200410122004210110032210400322130, 0, 1, 1, 3, [0o00300006032,
    0o10300006413], [0, 1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2)])
    (imports :=
      [(4, 0o124000010210000220100003110), (4, 0o231000020210000420200001120)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA357
