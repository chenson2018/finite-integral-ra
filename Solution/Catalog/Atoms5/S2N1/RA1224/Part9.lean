/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1224.Base
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part8

/-!
# The refutation of $1224_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1224

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110100001110, 0, 1, 1, 4, [0o00100032041, 0o10300024031, 0o10300034021,
    0o20100013240], [0, 1, 2, 3]⟩,
   ⟨4, 0o121000010210000220200001120, 0, 1, 3, 3, [0o30300034210, 0o40100003241], [0, 1]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (1, 1), (1, 2), (1, 4), (1, 5)])
    (imports :=
      [(5, 0o111100010111000110110001110400011130), (5, 0o111100010134000110110001410100013110),
       (5, 0o113100010141000110410004330100011110), (5, 0o112100010134000110210002420200013120),
       (5, 0o113200010122000110220004220300022240)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1224
