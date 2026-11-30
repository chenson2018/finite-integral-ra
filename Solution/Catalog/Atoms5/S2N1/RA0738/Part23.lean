/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part19
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part22

/-!
# The refutation of $738_{1316}$, part 23
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 23. -/
def lemmas23 : List CycleCode.ChunkLemma :=
  [⟨5, 0o213300020333000140420004430300044240, 0, 1, 3, 3, [0o00500530124, 0o10400351042,
    0o20000021435, 0o30100021354, 0o40100004350, 0o40000002015], [0, 1, 2, 3, 4, 5, 5, 5, 5, 5, 5,
    4]⟩]

/-- The networks of the lemmas of part 23 are well formed and occur in no representation. -/
theorem dead23 : ∀ p ∈ lemmas23.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas19.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (1, 3), (1, 4), (1, 2), (0, 0)])
    (imports :=
      [(6, 0o143110010333200340424004430340014240100123310),
       (6, 0o133230010344100440343004340420023330100414210),
       (6, 0o244430020414100330444003130240033320100413310),
       (6, 0o244340020441100330444003330420041330100313210), (4, 0o243000020430000330400004430)])
    (CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
