/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part3

/-!
# The refutation of $2627_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o131000010310000330300001130, 0, 1, 4, 4, [0o00100013042, 0o00100012043, 0o10100032041],
    [0, 1, 2]⟩,
   ⟨4, 0o344000030440000440100004410, 0, 1, 3, 3, [0o20000031024, 0o30000010324, 0o40000013024,
    0o30000010234, 0o50000013024, 0o40000012034, 0o50000012034, 0o60200032410], [0, 1, 2, 3, 4, 5,
    6, 7]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 3), (1, 4), (1, 5), (0, 0), (1, 6)])
    (imports :=
      [(5, 0o334300030141000310410004440200031120), (5, 0o114300010143000110430004440400033340),
       (5, 0o443100040143000410430003440100013310), (5, 0o144300010443000440320004430100033210),
       (5, 0o414300040434000140430004340100034310), (5, 0o414300040434000140430004340200034320),
       (5, 0o344400030444000440330004430100044310)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
