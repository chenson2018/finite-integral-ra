/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part12
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part13

/-!
# The refutation of $2627_{3013}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨6, 0o423230040414100240423003140320024230300313230, 0, 1, 4, 4, [0o00300006431,
    0o11300006412, 0o20300326450, 0o00300006451, 0o30200003624], [0, 0, 1, 1, 2, 3, 4, 4]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 4), (2, 0), (0, 5)])
    (imports :=
      [(4, 0o244000020440000440200004420), (4, 0o143000010430000440100003310),
       (6, 0o414230040413200140214004120410023140300324130), (4, 0o144000010430000440100004310)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
