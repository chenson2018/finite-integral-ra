/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1224.Base
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part3

/-!
# The refutation of $1224_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1224

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o114300010141000110410003330200041120, 0, 1, 2, 4, [0o00500504312, 0o10500504312,
    0o00500504213, 0o10500504213, 0o20500543210, 0o30100043251], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o112100010121000110210002220200011120, 0, 1, 1, 3, [0o40000432015, 0o50000432015,
    0o50000342015, 0o50000243015], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 5), (1, 0), (0, 6), (1, 1), (1, 3), (1, 4)])
    (imports :=
      [(6, 0o213440020412100130141004110410032330300311140),
       (6, 0o233440020412100430141004110410032330300311140),
       (6, 0o133420010114300410141004110410033330200241120),
       (6, 0o411220030114400110144001110440023330400233330),
       (6, 0o111210010112100110121001110210022220400111130),
       (6, 0o111230010112100110121001110210022220400411130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1224
