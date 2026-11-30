/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0803.Base
public import Solution.Catalog.Atoms5.S2N1.RA0803.Part3

/-!
# The refutation of $803_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA803

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o213000020310000140400004130, 0, 1, 2, 4, [0o00200012430, 0o10000032014], [0, 1]⟩,
   ⟨4, 0o134000010320000440400003230, 0, 1, 1, 2, [0o20200032410, 0o00000030124, 0o30200032410,
    0o40000030124], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (0, 4), (0, 3), (0, 2)])
    (imports :=
      [(5, 0o431400030321000440420001230300031240), (5, 0o231400020133000410320001440300034240),
       (5, 0o133400010332000440210004420400032130), (5, 0o133400010432000430210004420400032130),
       (5, 0o431400030321000440420001230400031230)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA803
