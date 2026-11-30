/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0583.Base
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part3

/-!
# The refutation of $583_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA583

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o323100040234000220340004440300013340, 0, 1, 4, 1, [0o00100320451, 0o10000032015], [0, 1,
    1]⟩,
   ⟨5, 0o434400030324000440410003230200033120, 0, 1, 1, 3, [0o20500531042, 0o11100031452,
    0o30000043125], [0, 1, 2]⟩,
   ⟨5, 0o432300030434000430420002430100043210, 0, 1, 2, 2, [0o40200132540], [0]⟩,
   ⟨5, 0o224300020442000230420003330100042210, 0, 1, 3, 3, [0o50100432051, 0o60100423051,
    0o70300435210, 0o100100031254], [0, 1, 2, 3]⟩,
   ⟨5, 0o244200020244000320420003330300023240, 0, 1, 1, 3, [0o100100041253, 0o111100021450], [0,
    1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 6), (0, 3)])
    (imports :=
      [(6, 0o244330020423300330144003210330044340100443410),
       (5, 0o243400020434000330440004430100033310),
       (6, 0o231310020243300420233001320310044440300144140),
       (6, 0o332110040443400430234002320340014440100133310),
       (6, 0o432210030413400430442002130420024330300132240),
       (6, 0o223340020423400230214004220310044140300333140),
       (6, 0o223340020323400240214004220310044140300333140),
       (6, 0o212430020344200140434002330420033430100423210),
       (5, 0o443200030343000340320004340400024230), (5, 0o343200040434000330320004440100023210)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA583
