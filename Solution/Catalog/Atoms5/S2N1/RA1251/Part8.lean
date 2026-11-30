/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1251.Base
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part7

/-!
# The refutation of $1251_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1251

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨4, 0o212000020210000120400002130, 0, 1, 1, 4, [0o00000002314, 0o10100002341, 0o20000002134,
    0o30000002134, 0o40100003142], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 1), (2, 1), (2, 0), (0, 0)])
    (imports :=
      [(5, 0o123100010223000220120004210300014240), (4, 0o232000020310000440400002130),
       (5, 0o132100010223000420130002210400014430), (5, 0o132100010224000420130002210200013420),
       (4, 0o132000010320000440300002240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1251
