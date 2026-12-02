/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1875.Base

/-!
# The refutation of $1875_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1875

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o312420030211300120123002110410041240100233110, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o113120010213100120132003110230013320200212320, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o413220040211400120124003110310021230100244110, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o413210040211300120123003110320021230200133220, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o312320030212300120113002110310032130200233120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o113120010312100130132003110230012320300212330, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o314120030412100140142004110240012420400212440, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o412310040211300120123002110320031230200133220, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o112420010211300120123002110410041240100233110, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o112320010212300120113002110310032130200233120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o212320020211400120124002110310031230100244110, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o213210020211300120123003110320021230200133220, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o212320020212300120113002110310032130200233120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o113220010214100120142003110130024410100212310, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o213220020211400120124003110310021230100244110, 0, 1, 3, 4, [], []⟩]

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

end RACatalog.S4N0.RA1875
