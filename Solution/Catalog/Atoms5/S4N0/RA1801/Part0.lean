/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1801.Base

/-!
# The refutation of $1801_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1801

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o423140040214300220242003120430014440400432340, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o124340010444200240224004420320034230100424210, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o323230030323200230212003220210023120300322130, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o322310030312200230323002130220032220300123230, 0, 1, 2, 1, [], []⟩,
   ⟨6, 0o322310030314200230333002130220034320400123240, 0, 1, 2, 1, [], []⟩,
   ⟨6, 0o233440020322200330213003220310042130300423130, 0, 1, 2, 3, [], []⟩]

/-- The networks of the lemmas of part 0 are well formed and occur in no representation. -/
theorem dead0 : ∀ p ∈ lemmas0.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1801
