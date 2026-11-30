/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part52
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part55

/-!
# The refutation of $1850_{3013}$, part 56
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 56. -/
def lemmas56 : List CycleCode.ChunkLemma :=
  [⟨4, 0o422000040210000220100002110, 0, 1, 4, 4, [0o00300014320, 0o10300014320, 0o20300014320,
    0o30200020431, 0o40100003142], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o421000040240000220100001410, 0, 1, 3, 3, [0o50100032041, 0o60000013024, 0o70100010243,
    0o100000013024], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 56 are well formed and occur in no representation. -/
theorem dead56 : ∀ p ∈ lemmas56.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas22.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas55.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 3), (0, 0), (2, 2), (2, 4)])
    (imports :=
      [(5, 0o422100040124000210420002240100014210), (5, 0o422100040224000220420002240100014210),
       (5, 0o422100040424000240420002240100014210), (5, 0o144200010421000440140004210200021420),
       (5, 0o214100020224000120420004240400014240), (5, 0o412200040412000140310002130300022130),
       (5, 0o212300020143000110430002440100033310), (5, 0o123200010431000240340003330100021410),
       (5, 0o212300020143000110430002440300033330)])
    (CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead55 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
