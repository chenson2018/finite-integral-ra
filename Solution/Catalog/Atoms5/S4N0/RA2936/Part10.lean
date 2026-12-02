/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2936.Base

/-!
# The refutation of $2936_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2936

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨7, 0o124124010241310220344104430414011440410234140204114120, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o111214010414140140141401110244024420130111410404444340, 0, 1, 4, 3, [], []⟩,
   ⟨7, 0o141211010412420440434101140414022340140144110101214410, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o141224010412110440431401140441022340410211440204141120, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o121421010214240220434101140441044340140224410201411420, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o124112010241420220341404430441011440140141410102241410, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o121213010414440240411401140214024120410141140303444130, 0, 1, 3, 3, [], []⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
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

end RACatalog.S4N0.RA2936
