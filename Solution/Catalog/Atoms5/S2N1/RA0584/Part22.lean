/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part13
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part21

/-!
# The refutation of $584_{1316}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨7, 0o232311020111330410112202110123041110420142230101424210, 0, 1, 3, 3, [0o00023501647,
    0o11607130546, 0o20535701642], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 20), (0, 0), (2, 10)])
    (imports :=
      [(8, 0o112441110132211110332112440112332410124322110321112240111143210),
       (7, 0o413113030213210120411204130321014140120121210304121240),
       (8, 0o113221110133211110433114430112224410123224110331112240111124410)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
