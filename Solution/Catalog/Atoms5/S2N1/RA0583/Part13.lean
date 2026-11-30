/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0583.Base
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part12

/-!
# The refutation of $583_{1316}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA583

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨5, 0o112200010122000110220002220400022230, 0, 1, 3, 4, [0o00100431052, 0o10300005102,
    0o20100001450, 0o20100001350, 0o20100001250], [0, 1, 2, 3, 2, 4, 2, 3, 2]⟩,
   ⟨5, 0o212100020214000120210002120200013120, 0, 1, 2, 4, [0o30400053142, 0o40500504231], [0,
    1]⟩,
   ⟨5, 0o333200040122000410220004220100022210, 0, 1, 4, 4, [0o50400053241, 0o60500503241], [0,
    1]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (1, 0), (0, 0), (2, 4), (3, 2), (3, 3), (3, 4)])
    (imports :=
      [(6, 0o122110010221100220432002230320011440100112210), (4, 0o442000030420000330200002220),
       (4, 0o234000020320000440400003230), (6, 0o232110020342200440122002310220012220100122210),
       (6, 0o244240020113200310122003110220024220100322210),
       (6, 0o422210030113400210142002110420024330300132240),
       (6, 0o322140040222100220142002210420012330300312240)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA583
