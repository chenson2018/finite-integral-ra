/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1204.Base
public import Solution.Catalog.Atoms5.S2N1.RA1204.Part0

/-!
# The refutation of $1204_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1204

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o311100040311000140310001140400011130, 0, 1, 4, 1, [0o00500543012], [0]⟩,
   ⟨5, 0o311100040312000140310001140400012130, 0, 1, 4, 1, [0o10300305412], [0]⟩,
   ⟨5, 0o111100010113000110310001140400014130, 0, 1, 2, 1, [0o20400450312, 0o10500503412], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(6, 0o113110010311100140113004110310011140400114130),
       (6, 0o214130020413100130111003110110014110400411130),
       (6, 0o311110040231200120431001430110011410400121130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1204
