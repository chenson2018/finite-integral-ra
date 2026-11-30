/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1881.Base
public import Solution.Catalog.Atoms5.S4N0.RA1881.Part3

/-!
# The refutation of $1881_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1881

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o124000010420000240200004220, 0, 1, 4, 4, [0o00400043210], [0]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(5, 0o224400020124000210420004240200044220)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1881
