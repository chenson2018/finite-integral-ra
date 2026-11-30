/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1017.Base
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part1

/-!
# The refutation of $1017_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1017

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o441440030414400330144001110110033310200333120, 0, 1, 3, 3, [0o00300046210,
    0o00300036210, 0o10100043062], [0, 1, 0, 0, 2]⟩,
   ⟨6, 0o114330010414400130144003110110043310200433120, 0, 1, 3, 3, [0o00300046210,
    0o00300036210, 0o10100043062], [0, 1, 0, 0, 2]⟩,
   ⟨6, 0o134330010414400430144003110110043310200433120, 0, 1, 1, 3, [0o21100051462,
    0o30300036210, 0o30300046210], [0, 1, 1, 1, 2]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 2), (0, 8), (0, 3)])
    (imports :=
      [(5, 0o414400030134000110110003410200033120), (5, 0o444100030441000330310003340200011120),
       (5, 0o413300030431000130110004410200041120), (5, 0o114400010431000130110003410200031120)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1017
