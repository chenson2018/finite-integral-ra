/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2903.Base
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part0

/-!
# The refutation of $2903_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2903

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o434100040441000340410004440400011140, 0, 1, 1, 3, [0o00300345210], [0]⟩,
   ⟨5, 0o444100040441000440310004430100011110, 0, 1, 1, 2, [0o10200124530], [0]⟩,
   ⟨5, 0o434100040441000340410004440200011120, 0, 1, 1, 3, [0o20300345210], [0]⟩,
   ⟨5, 0o434100040441000340410004440300011130, 0, 1, 1, 3, [0o30300345210], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(6, 0o444410040434100440431004340410044340400111140),
       (6, 0o342410030434100440241002320210044420100111110),
       (6, 0o444410040434100440431004340410044340200111120),
       (6, 0o444410040434100440431004340410044340300111130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2903
