/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part12
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part14

/-!
# The refutation of $2627_{3013}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨6, 0o334210030223400320234004220430023340100144310, 0, 1, 4, 4, [0o00300006305,
    0o10300006210, 0o20300406135, 0o30300006251], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 4), (0, 5), (2, 0), (1, 0)])
    (imports :=
      [(4, 0o143000010430000440100003310), (4, 0o144000010430000440100004310),
       (6, 0o423230040414100240423003140320024230300313230), (4, 0o244000020440000440200004420)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
