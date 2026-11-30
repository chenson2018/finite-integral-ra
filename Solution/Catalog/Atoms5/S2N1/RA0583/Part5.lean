/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0583.Base
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part4

/-!
# The refutation of $583_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA583

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o234000020320000440400003230, 0, 1, 1, 4, [0o00200013420, 0o10000003214], [0, 1]⟩,
   ⟨4, 0o243000020430000330400004430, 0, 1, 2, 3, [0o20000031024, 0o20000021034, 0o30300004032],
    [0, 1, 2]⟩,
   ⟨4, 0o224000020420000230200003220, 0, 1, 4, 3, [0o40100013042, 0o40100002143, 0o50100023140],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (1, 0), (1, 2), (0, 0), (1, 3), (1, 4)])
    (imports :=
      [(5, 0o434400030324000440410003230200033120), (5, 0o323100040234000220340004440300013340),
       (5, 0o432300030434000430420002430100043210), (4, 0o244000020440000330200003320),
       (5, 0o224300020442000230420003330100042210), (5, 0o244200020244000320420003330300023240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA583
