/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part1
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part10
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part11

/-!
# The refutation of $40_{83}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222100010421000130110001120400022230, 0, 1, 1, 3, [0o00000230415, 0o10000034015,
    0o20100004351, 0o30300005013], [0, 1, 2, 3, 2, 3]⟩,
   ⟨5, 0o344400040211000310430003230200032410, 0, 1, 1, 4, [0o40000134025, 0o50500534021,
    0o60000213045], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 0), (1, 0), (1, 1), (2, 1), (2, 3), (2, 2)])
    (imports :=
      [(6, 0o311110040112100220231002210210021410400222230),
       (5, 0o112100020123000220310001140400024230), (4, 0o212000010320000240300001140),
       (4, 0o234000010320000440100003120), (6, 0o232330010412100430444001230410041330400423230),
       (6, 0o442340030412100330444001230410041330400323230),
       (6, 0o413340030223300210143004120310044340400344230)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
