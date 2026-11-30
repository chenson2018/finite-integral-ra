/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2903.Base
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part6
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part9

/-!
# The refutation of $2903_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2903

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨4, 0o331000030210000320100001110, 0, 1, 1, 4, [0o00400043120, 0o10400043120], [0, 1]⟩,
   ⟨4, 0o431000040210000320100001110, 0, 1, 1, 4, [0o12300014320, 0o20300004321, 0o11300024130],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 6)])
    (imports :=
      [(5, 0o442100040331000430210002320100011110), (5, 0o243100020331000430210003320100011110),
       (5, 0o111100010234000120430001340200014320)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2903
