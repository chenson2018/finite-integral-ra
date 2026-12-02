/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part3

/-!
# The refutation of $739_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o444100030434000330110003410400013130, 0, 1, 4, 1, [0o00200130524, 0o10500510324,
    0o20200310524, 0o30100231054], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2), (0, 3), (1, 0)])
    (imports :=
      [(6, 0o441130030414300330411001130210013120300441140),
       (6, 0o131220010441300430311001340430021130300241440),
       (6, 0o344430040411300330411003130210031120300441140),
       (6, 0o311330040344300140413001330410043130400444130)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
