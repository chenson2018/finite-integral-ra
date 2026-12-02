/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part20

/-!
# The refutation of $2690_{3013}$, part 21
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 21. -/
def lemmas21 : List CycleCode.ChunkLemma :=
  [⟨4, 0o143000010210000420400003140, 0, 1, 4, 3, [0o00100001043, 0o10100021043, 0o20100003042,
    0o30100021340, 0o40100001243, 0o50100003042], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 21 are well formed and occur in no representation. -/
theorem dead21 : ∀ p ∈ lemmas21.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (3, 0), (2, 0), (0, 8), (3, 1), (1, 0)])
    (imports :=
      [(4, 0o434000040430000340100004310), (5, 0o211100020434000140430001340200014320),
       (4, 0o341000030410000440100001110), (5, 0o213100020434000140130003310400014340),
       (5, 0o414300040234000120310004330200034120), (4, 0o341000030410000440300001130)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
