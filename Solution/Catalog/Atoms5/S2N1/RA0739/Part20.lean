/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part19

/-!
# The refutation of $739_{1316}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨5, 0o414400030132000110320003440400032230, 0, 1, 4, 4, [0o00200104523, 0o10200201534,
    0o20300405213], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 24), (2, 9), (1, 29)])
    (imports :=
      [(6, 0o433440030342200440314004340130032110100323410),
       (6, 0o231110020342300440343001340330012340300144440),
       (6, 0o431440030423200430341001240310034340400321130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
