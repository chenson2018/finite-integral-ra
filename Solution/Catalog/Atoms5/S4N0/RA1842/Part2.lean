/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1842.Base
public import Solution.Catalog.Atoms5.S4N0.RA1842.Part1

/-!
# The refutation of $1842_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1842

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o443000040430000440400003340, 0, 1, 2, 2, [0o00000010234, 0o00000010324, 0o10200031420],
    [0, 1, 2]⟩,
   ⟨4, 0o433000040330000330300003330, 0, 1, 2, 3, [0o20000032014, 0o30100032140], [0, 1]⟩,
   ⟨4, 0o433000040330000330200003320, 0, 1, 1, 4, [0o40400043012, 0o40400042013, 0o50000003214],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8)])
    (imports :=
      [(5, 0o444200040332000430410004340200022120), (5, 0o424300040244000220220004420300034230),
       (5, 0o433200040332000330320003330300022230), (5, 0o433300040333000330330003330200033320),
       (5, 0o414100040334000130230004320300014330), (5, 0o332100030434000340340002330400014440)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1842
