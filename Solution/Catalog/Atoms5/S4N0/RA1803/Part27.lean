/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part26

/-!
# The refutation of $1803_{3013}$, part 27
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 27. -/
def lemmas27 : List CycleCode.ChunkLemma :=
  [⟨4, 0o141000010410000440400001140, 0, 1, 2, 2, [0o00000032014, 0o10400042013, 0o10400043012,
    0o20400043210], [0, 1, 2, 3]⟩,
   ⟨4, 0o142000010420000440200002220, 0, 1, 4, 4, [0o10000003214, 0o30100002041], [0, 1]⟩]

/-- The networks of the lemmas of part 27 are well formed and occur in no representation. -/
theorem dead27 : ∀ p ∈ lemmas27.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 0)])
    (imports :=
      [(5, 0o114200010142000110420004440200022220), (5, 0o222400020141000210410002440400041140),
       (5, 0o442200040141000410410002440400021140), (4, 0o224000020420000240400004240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
