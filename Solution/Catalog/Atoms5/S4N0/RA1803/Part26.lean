/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part23
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part25

/-!
# The refutation of $1803_{3013}$, part 26
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 26. -/
def lemmas26 : List CycleCode.ChunkLemma :=
  [⟨5, 0o114200010142000110420004440200022220, 0, 1, 4, 4, [0o00200431502, 0o10100002051], [0,
    1]⟩,
   ⟨5, 0o222400020141000210410002440400041140, 0, 1, 4, 3, [0o20200104532, 0o30100002154,
    0o31000002145, 0o40100104352, 0o40100104253, 0o30100003154, 0o51300035120, 0o60200002514], [0,
    1, 2, 3, 1, 4, 5, 6, 7]⟩,
   ⟨5, 0o442200040141000410410002440400021140, 0, 1, 3, 3, [0o70300315240, 0o31000001045,
    0o41300135240, 0o41300125340, 0o100100132054, 0o30100001054], [0, 1, 2, 1, 3, 1, 4, 5, 1]⟩]

/-- The networks of the lemmas of part 26 are well formed and occur in no representation. -/
theorem dead26 : ∀ p ∈ lemmas26.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (0, 0), (3, 1), (1, 3), (3, 2), (2, 0), (1, 4), (3, 3), (3, 4)])
    (imports :=
      [(6, 0o141210010412100440424001140410022240200114120), (4, 0o224000020420000240400004240),
       (6, 0o423440040441100240122003410330041230100412310), (4, 0o432000040320000330200002220),
       (6, 0o424340040414100240212004120410034140300412130),
       (5, 0o441100040244000420440001440100014410), (4, 0o442000040320000430200002220),
       (6, 0o431410040342400330313001430410042140200143120),
       (6, 0o444320040114400410144004110320034430100244210)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
