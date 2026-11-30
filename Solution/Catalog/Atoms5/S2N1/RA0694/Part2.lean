/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0694.Base
public import Solution.Catalog.Atoms5.S2N1.RA0694.Part1

/-!
# The refutation of $694_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA694

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o321000040110000210100001110, 0, 1, 2, 4, [0o00200003412, 0o10300014320], [0, 1]⟩,
   ⟨4, 0o234000020110000410100003110, 0, 1, 2, 3, [0o10200003412, 0o20200013420], [0, 1]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(5, 0o121100010123000210410001230100014110), (5, 0o321100040432000230310001440100012110),
       (5, 0o441100030224000320420001230100013210)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA694
