/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0684.Base

/-!
# The refutation of $684_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA684

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o241330020222200320111001210110042110400421130, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o142330010222200320111002210110042110400421130, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o422330030111100210111002110110041110400411130, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o411410030112400110123001110310032240100134110, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o242130020112300310141002110310012340100441110, 0, 1, 3, 3, [], []⟩]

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

end RACatalog.S2N1.RA684
