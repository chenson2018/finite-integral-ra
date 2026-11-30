/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part41

/-!
# The refutation of $1850_{3013}$, part 42
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 42. -/
def lemmas42 : List CycleCode.ChunkLemma :=
  [⟨5, 0o332300030231000320210002320100031110, 0, 1, 4, 4, [0o00200320541, 0o10100023054,
    0o20500513240, 0o30300205341], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 42 are well formed and occur in no representation. -/
theorem dead42 : ∀ p ∈ lemmas42.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 19), (2, 0), (1, 22), (0, 34)])
    (imports :=
      [(6, 0o213330020123200110431003240140033310200321420),
       (5, 0o212300020143000110430002440100033310),
       (6, 0o444140040322100430231004220310012330300411130),
       (6, 0o142320010413100440444002140330033430200214320)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
