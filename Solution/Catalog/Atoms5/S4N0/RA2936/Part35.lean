/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2936.Base
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part34

/-!
# The refutation of $2936_{3013}$, part 35
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2936

open Cslib.RelationAlgebra

/-- The lemmas of part 35. -/
def lemmas35 : List CycleCode.ChunkLemma :=
  [⟨4, 0o333000030330000330300003330, 0, 1, 1, 3, [0o00000003214, 0o10000003124, 0o10000002134,
    0o20100032140], [0, 1, 2, 3]⟩,
   ⟨4, 0o344000030440000440300004430, 0, 1, 2, 3, [0o30200010432, 0o30200010423, 0o40200032410],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 35 are well formed and occur in no representation. -/
theorem dead35 : ∀ p ∈ lemmas35.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas34.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2), (0, 3), (0, 7), (0, 8)])
    (imports :=
      [(5, 0o333100030332000330320003330300012230), (5, 0o333100030333000330330003330200013320),
       (5, 0o333300030333000330330003330100033310), (5, 0o334400030244000320210004420300044130),
       (5, 0o324400030244000220320004430300044230)])
    (CycleCode.dead_cons dead34 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2936
