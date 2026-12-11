/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2464
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2472
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2478
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2480
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2481
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2488

/-!
# The refutation of $1891_{3013}$, part 2489
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2489. -/
def lemmas2489 : List CycleCode.ChunkLemma :=
  [⟨7, 0o131434010434210340434101340334044330410324340304114130, 0, 1, 1, 3, [0o01212340756,
    0o11774615230, 0o21774032651, 0o31771234056, 0o41021045367, 0o50534760251], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 2489 are well formed and occur in no representation. -/
theorem dead2489 : ∀ p ∈ lemmas2489.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2464.map (fun l => (l.n, l.code)),
       lemmas2472.map (fun l => (l.n, l.code)),
       lemmas2478.map (fun l => (l.n, l.code)),
       lemmas2480.map (fun l => (l.n, l.code)),
       lemmas2481.map (fun l => (l.n, l.code)),
       lemmas2488.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (4, 1), (3, 2), (2, 1), (0, 24), (5, 0)])
    (imports :=
      [(8, 0o343442430441433440331413430133441310113441310432343140143143310),
       (8, 0o314442130433431140413134340234443120341443330412314440311341130),
       (8, 0o312434430134433110313142330414444140333343130144314310243443420),
       (8, 0o431414240343424330441331440334143430134141310134234310124314310),
       (8, 0o314343330432444140113314310334432130414443340133434110134144310),
       (8, 0o441433340331344430214331320441341140113334410443431140234333420)])
    (CycleCode.dead_cons dead2464 <|
      CycleCode.dead_cons dead2472 <|
      CycleCode.dead_cons dead2478 <|
      CycleCode.dead_cons dead2480 <|
      CycleCode.dead_cons dead2481 <|
      CycleCode.dead_cons dead2488 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
