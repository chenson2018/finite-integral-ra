/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1874.Base
public import Solution.Catalog.Atoms5.S4N0.RA1874.Part0

/-!
# The refutation of $1874_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1874

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o434300040123000310320004230300033230, 0, 1, 3, 3, [0o00100214350, 0o10100304251], [0,
    1]⟩,
   ⟨5, 0o224300020443000240210004420400033140, 0, 1, 3, 3, [0o20000234015, 0o30100231450], [0,
    1]⟩,
   ⟨5, 0o224400020444000240220004420300044230, 0, 1, 3, 4, [0o30000231405, 0o40100234051], [0,
    1]⟩,
   ⟨5, 0o214300020443000140210004420400033140, 0, 1, 3, 3, [0o50000230415, 0o60100231450], [0,
    1]⟩,
   ⟨5, 0o214400020444000140220004420300044230, 0, 1, 3, 4, [0o60000231405, 0o70100230451], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)])
    (imports :=
      [(6, 0o331220030423300340433001240330023330300233330),
       (6, 0o341220030323300430344001230330023430300234330),
       (6, 0o421210040234300220343001330430024440300133330),
       (6, 0o422210040424300240434002240430024340300134330),
       (6, 0o422220040244400220444002440330024430400244340),
       (6, 0o411210040324300130343001230430024440300133330),
       (6, 0o421210040424300240434001240430024340300134330),
       (6, 0o421220040424400240433001240440024340400243440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1874
