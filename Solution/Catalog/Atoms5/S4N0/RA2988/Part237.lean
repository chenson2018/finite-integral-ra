/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2988.Base
public import Solution.Catalog.Atoms5.S4N0.RA2988.Part236

/-!
# The refutation of $2988_{3013}$, part 237
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2988

open Cslib.RelationAlgebra

/-- The lemmas of part 237. -/
def lemmas237 : List CycleCode.ChunkLemma :=
  [⟨4, 0o311000030110000110300001130, 0, 1, 1, 2, [0o00100010342], [0]⟩,
   ⟨4, 0o321000030210000220300001130, 0, 1, 1, 1, [0o10100010342], [0]⟩,
   ⟨4, 0o312000030210000120300002130, 0, 1, 1, 1, [0o20000010324], [0]⟩,
   ⟨4, 0o322000030220000220300002230, 0, 1, 1, 2, [0o30000010324], [0]⟩]

/-- The networks of the lemmas of part 237 are well formed and occur in no representation. -/
theorem dead237 : ∀ p ∈ lemmas237.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas236.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 14), (0, 22)])
    (imports :=
      [(5, 0o312100030111000110430002140400011340), (5, 0o321200030111000210430001140400021340),
       (5, 0o312100030211000120340002130400011440), (5, 0o322200030221000220340002230400021440)])
    (CycleCode.dead_cons dead236 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2988
