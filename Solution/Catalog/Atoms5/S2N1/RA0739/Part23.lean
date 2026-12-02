/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part22

/-!
# The refutation of $739_{1316}$, part 23
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 23. -/
def lemmas23 : List CycleCode.ChunkLemma :=
  [⟨5, 0o424100030244000220440003330100013310, 0, 1, 4, 4, [0o00200341502, 0o10200102534], [0,
    1]⟩]

/-- The networks of the lemmas of part 23 are well formed and occur in no representation. -/
theorem dead23 : ∀ p ∈ lemmas23.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 11)])
    (imports :=
      [(6, 0o343420040421200330313004240340031140300224340),
       (6, 0o133330010343100440322004340440044230300412340)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
