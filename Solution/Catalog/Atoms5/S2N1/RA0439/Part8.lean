/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0439.Base
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part7

/-!
# The refutation of $439_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA439

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o212240020211400120132002110320021440200332220, 0, 1, 1, 4, [0o00000325406,
    0o10100425360, 0o10100534260], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (1, 0)])
    (imports :=
      [(6, 0o112230010212300120241002120410022330100441110),
       (6, 0o122140010213200220124002110320014240100323210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA439
