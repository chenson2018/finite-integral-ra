/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part56

/-!
# The refutation of $1850_{3013}$, part 57
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 57. -/
def lemmas57 : List CycleCode.ChunkLemma :=
  [⟨5, 0o112100010142000110210002420100012110, 0, 1, 4, 4, [0o00200001520, 0o10300005032,
    0o10300005034, 0o00200000532], [0, 1, 1, 2, 3]⟩,
   ⟨5, 0o211100020413000140210001120100013110, 0, 1, 4, 4, [0o10300005124, 0o00200001520,
    0o01200000531], [0, 1, 2, 2]⟩,
   ⟨5, 0o311100030413000140210001120100013110, 0, 1, 4, 4, [0o00200001520, 0o01200000531], [0, 0,
    1, 1, 1]⟩,
   ⟨5, 0o413100040444000140110003410200014120, 0, 1, 1, 4, [0o00100002350, 0o01100002350,
    0o11300005142], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 57 are well formed and occur in no representation. -/
theorem dead57 : ∀ p ∈ lemmas57.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas56.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0)])
    (imports :=
      [(4, 0o421000040240000220100001410), (4, 0o422000040210000220100002110)])
    (CycleCode.dead_cons dead56 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
