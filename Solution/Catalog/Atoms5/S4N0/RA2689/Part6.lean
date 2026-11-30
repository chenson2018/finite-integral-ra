/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2689.Base
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part5

/-!
# The refutation of $2689_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2689

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨6, 0o431220040224400320244001220430024440200244320, 0, 1, 4, 1, [0o00002543106,
    0o10300306145, 0o20200041653], [0, 1, 2]⟩,
   ⟨6, 0o431220040224400320244001220440024440200244420, 0, 1, 3, 4, [0o30104213560,
    0o10000045216, 0o20100412560], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 6), (0, 7), (1, 18)])
    (imports :=
      [(7, 0o122432010432210240244202320442042440210324420402122140),
       (6, 0o424230040424200240123004210420024240400323240),
       (6, 0o424240040424200240124004210420024240300424230),
       (7, 0o242424020421240440424202240324041230120224210304424230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2689
