/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part18
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part27

/-!
# The refutation of $1854_{3013}$, part 28
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 28. -/
def lemmas28 : List CycleCode.ChunkLemma :=
  [⟨4, 0o444000040440000440400004440, 0, 1, 3, 3, [0o00000031024, 0o10200010432, 0o00000021034,
    0o20000032104, 0o30000032104, 0o10200010423, 0o30000023104, 0o40200010432], [0, 1, 2, 3, 4, 5,
    6, 7]⟩]

/-- The networks of the lemmas of part 28 are well formed and occur in no representation. -/
theorem dead28 : ∀ p ∈ lemmas28.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas18.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 10), (1, 11), (1, 12), (1, 13), (0, 1)])
    (imports :=
      [(5, 0o444300040443000440430004440100033310), (5, 0o434400040344000330410004440400044140),
       (5, 0o444300040443000440430004440300033330), (5, 0o444400040443000440430004440300043330),
       (5, 0o434400040344000330440004440400044440)])
    (CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
