/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part25

/-!
# The refutation of $739_{1316}$, part 26
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 26. -/
def lemmas26 : List CycleCode.ChunkLemma :=
  [⟨5, 0o312200040341000140310002340100021110, 0, 1, 4, 4, [0o00500513240, 0o10300215340], [0,
    1]⟩,
   ⟨5, 0o444300030133000310330003440400044430, 0, 1, 1, 4, [0o20500512304, 0o20500513204], [0,
    1]⟩]

/-- The networks of the lemmas of part 26 are well formed and occur in no representation. -/
theorem dead26 : ∀ p ∈ lemmas26.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 1), (1, 21)])
    (imports :=
      [(6, 0o421230030342100240341001340110022310200411120),
       (6, 0o334110040332100440413003430410012130200114120),
       (6, 0o413130030444300130133004310330013440400444430)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
