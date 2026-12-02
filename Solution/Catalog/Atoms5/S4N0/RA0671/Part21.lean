/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA0671.Base
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part18
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part20

/-!
# The refutation of $671_{3013}$, part 21
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA671

open Cslib.RelationAlgebra

/-- The lemmas of part 21. -/
def lemmas21 : List CycleCode.ChunkLemma :=
  [⟨5, 0o442100040243000420430002440100013310, 0, 1, 2, 2, [0o00000013245, 0o10000304125], [0,
    1]⟩,
   ⟨5, 0o443100040243000420430003440100013310, 0, 1, 2, 3, [0o20000013245, 0o31400053241], [0,
    1]⟩]

/-- The networks of the lemmas of part 21 are well formed and occur in no representation. -/
theorem dead21 : ∀ p ∈ lemmas21.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 11), (0, 7)])
    (imports :=
      [(6, 0o133120010442200340241003420410012440100221110),
       (6, 0o344210030113200410243004120420023440100123210),
       (6, 0o133120010443300340241003420410013440100231110),
       (6, 0o322110030113200210344002130440013440200124420)])
    (CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA671
