/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0698.Base
public import Solution.Catalog.Atoms5.S2N1.RA0698.Part3

/-!
# The refutation of $698_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA698

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o233000020330000440400004430, 0, 1, 3, 3, [0o00100013240], [0]⟩,
   ⟨4, 0o243000020430000330300004440, 0, 1, 3, 4, [0o10000003214], [0]⟩,
   ⟨4, 0o332000040420000430100002210, 0, 1, 2, 2, [0o20400043210, 0o30300004132], [0, 1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 3), (0, 4)])
    (imports :=
      [(5, 0o444400030233000320330003440400034430), (5, 0o444300030243000320430003330300044440),
       (5, 0o112200010332000140420002430100022210), (5, 0o212200020243000120430002330300024440)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA698
