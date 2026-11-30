/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0705.Base
public import Solution.Catalog.Atoms5.S2N1.RA0705.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0705.Part4

/-!
# The refutation of $705_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA705

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o221000020110000210400001130, 0, 1, 1, 4, [0o00400041032, 0o10400041023], [0, 1]⟩,
   ⟨4, 0o221000020340000240100001310, 0, 1, 2, 3, [0o20400042310, 0o31100003140, 0o30300004023,
    0o40100021043], [0, 1, 2, 3, 1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 0), (1, 3)])
    (imports :=
      [(5, 0o414200030421000130110003210200021120), (5, 0o413200030412000130110004110200022120),
       (5, 0o213200020234000120210004420100023110), (4, 0o231000020310000440200001120),
       (5, 0o344200040142000310210003320200022120)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA705
