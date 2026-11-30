/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part12

/-!
# The refutation of $1688_{3013}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨5, 0o224400020312000230210004120300042130, 0, 1, 2, 2, [0o00100103254, 0o10200004530,
    0o20200004530], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 0), (0, 1)])
    (imports :=
      [(6, 0o312240030212400120342002130420022440100442210), (4, 0o224000020420000240200004220),
       (4, 0o424000040420000240200004220)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
