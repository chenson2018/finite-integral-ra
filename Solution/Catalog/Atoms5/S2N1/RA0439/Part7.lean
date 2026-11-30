/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0439.Base
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part6

/-!
# The refutation of $439_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA439

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨6, 0o122140010213200220124002110320014240100323210, 0, 1, 2, 2, [0o02300006351,
    0o13100354260], [0, 1, 0]⟩,
   ⟨6, 0o122140010213200220124002110320014240400323230, 0, 1, 2, 2, [0o02300006351,
    0o13100354260], [0, 1, 0]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 2)])
    (imports :=
      [(4, 0o211000020110000110200001120), (6, 0o112230010212300120241002120410022330100441110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA439
