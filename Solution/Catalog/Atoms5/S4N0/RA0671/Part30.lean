/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA0671.Base
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part2
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part29

/-!
# The refutation of $671_{3013}$, part 30
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA671

open Cslib.RelationAlgebra

/-- The lemmas of part 30. -/
def lemmas30 : List CycleCode.ChunkLemma :=
  [⟨4, 0o244000020440000440200004420, 0, 1, 1, 2, [0o00000031204], [0]⟩,
   ⟨4, 0o344000030440000440200004420, 0, 1, 1, 2, [0o10000031204], [0]⟩,
   ⟨4, 0o223000020320000230200003220, 0, 1, 4, 4, [0o20000010324, 0o30100013042, 0o30100002143,
    0o41400042310], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 30 are well formed and occur in no representation. -/
theorem dead30 : ∀ p ∈ lemmas30.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 6), (1, 7), (0, 0)])
    (imports :=
      [(5, 0o424100040422000240410004240100012110), (5, 0o434100040422000340410004240100012110),
       (5, 0o223400020324000230210003220100044110), (5, 0o224300020342000230420004440100032210),
       (5, 0o444400040323000430320004230300043230)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA671
