/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2935.Base
public import Solution.Catalog.Atoms5.S4N0.RA2935.Part3

/-!
# The refutation of $2935_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2935

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o141000010440000440100001410, 0, 1, 4, 3, [0o00000002314, 0o10200012403, 0o20000020314,
    0o30000032014, 0o40100012043], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o443000040110000410400003140, 0, 1, 1, 4, [0o50300004213, 0o60200003412, 0o70300014230],
    [0, 1, 2]⟩,
   ⟨4, 0o144000010410000440400004140, 0, 1, 3, 4, [0o100100013240, 0o110100013240,
    0o120100031240], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 3), (0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)])
    (imports :=
      [(5, 0o411400040141000110420001440300041230), (5, 0o431400040141000310440001440100041410),
       (5, 0o414400040114000110410004140300044130), (5, 0o114200010444000140140004410300024430),
       (5, 0o413400040441000140410003440400041140), (5, 0o114300010243000120140004410400033440),
       (5, 0o314100030344000130440004440100014410), (5, 0o414400040441000140410004440300041130),
       (5, 0o444400040144000410310004430300044130), (5, 0o444400040114000410410004140300044130),
       (5, 0o414400040444000140410004440300044130)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2935
