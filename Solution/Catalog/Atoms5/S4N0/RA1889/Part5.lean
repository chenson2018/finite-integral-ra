/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1889.Base
public import Solution.Catalog.Atoms5.S4N0.RA1889.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1889.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1889.Part4

/-!
# The refutation of $1889_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1889

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨7, 0o111111010432320140323201330243012220230133420301223330, 0, 1, 4, 4, [0o00006154237,
    0o10006125437, 0o20006154237, 0o32100450176, 0o42100450176, 0o52100450176, 0o32100540176,
    0o42100540176, 0o52100540176, 0o60000135427, 0o32100312076, 0o42100312076, 0o52100312076,
    0o40100451276, 0o40100541276], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 3, 4, 5, 6, 7, 8, 10, 11,
    12, 13, 4, 5, 14, 7, 8]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (1, 0), (1, 1), (0, 1), (0, 0), (0, 2), (2, 0)])
    (imports :=
      [(7, 0o111112010332440130423101340231012220210143320102411110),
       (7, 0o111113010233440120222101320431013240310142330103411110),
       (7, 0o111114010332440130423101340231012220210143320104411110),
       (6, 0o432110040324100330241002220410014440300111130),
       (6, 0o432110040324100330241002220410014440200111120),
       (6, 0o432110040324100330241002220410014440400111140),
       (6, 0o433240040332300330421003340210022220100431110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1889
