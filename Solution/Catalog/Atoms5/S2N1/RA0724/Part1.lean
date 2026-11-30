/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0724.Base
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part0

/-!
# The refutation of $724_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA724

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o113300010143000110330004340400044430, 0, 1, 1, 4, [0o00000041235], [0]⟩,
   ⟨5, 0o311100040433000130110001410400014130, 0, 1, 1, 2, [0o10100043251], [0]⟩,
   ⟨5, 0o432200030132000410220002420200022220, 0, 1, 3, 1, [0o20300415203, 0o30300405213], [0,
    1]⟩,
   ⟨5, 0o122200010234000220110002410400023130, 0, 1, 4, 1, [0o40000301245], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 8), (0, 14), (0, 28), (0, 27), (0, 33)])
    (imports :=
      [(6, 0o434410030311100440433003130110031410400114130),
       (6, 0o141130010313100340423001130310014240200414120),
       (6, 0o223240020122400210242004220210022320200332120),
       (6, 0o233240020322200440411004230210022120400321130),
       (6, 0o432140030312400440121002110210012220200331120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA724
