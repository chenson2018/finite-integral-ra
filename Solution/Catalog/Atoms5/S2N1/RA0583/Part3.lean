/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0583.Base
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part2

/-!
# The refutation of $583_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA583

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o244330020423300330144003210330044340100443410, 0, 1, 2, 4, [0o01000054136,
    0o00400060532, 0o10300006042], [0, 1, 2, 1]⟩,
   ⟨6, 0o231310020243300420233001320310044440300144140, 0, 1, 2, 4, [0o20100041263,
    0o20100031564, 0o30200013650, 0o10300006043, 0o30200014620], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o332110040443400430234002320340014440100133310, 0, 1, 4, 2, [0o20100034562,
    0o30200043601, 0o30200042601, 0o10300006132], [0, 1, 2, 3, 3]⟩,
   ⟨6, 0o432210030413400430442002130420024330300132240, 0, 1, 4, 3, [0o00000030146,
    0o30300016042, 0o00000051436, 0o40100034061], [0, 0, 1, 1, 2, 1, 1, 3]⟩,
   ⟨6, 0o223340020423400230214004220310044140300333140, 0, 1, 4, 4, [0o20100021564,
    0o31300016402, 0o30300006513, 0o21100030465], [0, 1, 1, 2, 3, 2]⟩,
   ⟨6, 0o223340020323400240214004220310044140300333140, 0, 1, 4, 4, [0o20100021564,
    0o31300016402, 0o30300006513, 0o21100040365], [0, 1, 1, 2, 3, 2]⟩,
   ⟨6, 0o212430020344200140434002330420033430100423210, 0, 1, 2, 2, [0o31000024136], [0]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o243400020434000330440004430100033310), (4, 0o244000020440000330200003320),
       (5, 0o343200040434000330320004440100023210), (5, 0o434300030343000440320003340100044210),
       (5, 0o324400040443000230440003330300034340)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA583
