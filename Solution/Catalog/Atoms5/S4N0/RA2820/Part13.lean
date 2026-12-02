/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part12

/-!
# The refutation of $2820_{3013}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨6, 0o332220030244400320444002440330024430200244320, 0, 1, 3, 4, [0o01400561023,
    0o10000453206, 0o20200120653, 0o30400461235], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (3, 0), (0, 4), (2, 3)])
    (imports :=
      [(6, 0o133320010421300340324003230240031220400234440),
       (6, 0o324420030322300230442004240310042430300232130),
       (6, 0o324240030312400230324004130420022240300444230),
       (6, 0o444230040424100440342004230420024440300312230)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
