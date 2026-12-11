/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2501
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2596

/-!
# The refutation of $1891_{3013}$, part 2597
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2597. -/
def lemmas2597 : List CycleCode.ChunkLemma :=
  [⟨6, 0o133340010343300330144003410430033440100434310, 0, 1, 2, 3, [0o00606104532,
    0o10606135420, 0o20100514263, 0o30300056423], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 2597 are well formed and occur in no representation. -/
theorem dead2597 : ∀ p ∈ lemmas2597.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2501.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2590.map (fun l => (l.n, l.code)),
       lemmas2596.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 4), (3, 0), (0, 13), (1, 6)])
    (imports :=
      [(7, 0o321441030133440210344301330134043410330444330101434310),
       (7, 0o312132030433410140331402330134013310430341340302144330),
       (7, 0o413324040313430130343403130413033440310243130104343110),
       (5, 0o413300040134000110430003340100034310)])
    (CycleCode.dead_cons dead2501 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2590 <|
      CycleCode.dead_cons dead2596 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
