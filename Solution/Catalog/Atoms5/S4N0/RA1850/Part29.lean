/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part15
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part17
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part28

/-!
# The refutation of $1850_{3013}$, part 29
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 29. -/
def lemmas29 : List CycleCode.ChunkLemma :=
  [⟨5, 0o232300020331000330210002320100031110, 0, 1, 4, 4, [0o00500543120, 0o10500523140,
    0o20500523140, 0o30300045321], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 29 are well formed and occur in no representation. -/
theorem dead29 : ∀ p ∈ lemmas29.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas15.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (1, 13), (1, 14), (0, 12)])
    (imports :=
      [(6, 0o134240010223300320331004230210023320100431110),
       (6, 0o434140040323100330321004230210013220300411130),
       (6, 0o444140040323100430321004230210013220300411130),
       (6, 0o341110030423200440444001240330013430200124320)])
    (CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
