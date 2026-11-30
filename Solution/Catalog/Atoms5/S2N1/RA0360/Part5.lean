/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0360.Base
public import Solution.Catalog.Atoms5.S2N1.RA0360.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0360.Part3

/-!
# The refutation of $360_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA360

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨5, 0o213300020143000110430004330100044410, 0, 1, 2, 2, [0o00400351204, 0o10500503412], [0,
    1]⟩,
   ⟨5, 0o431400030241000420310001340100031110, 0, 1, 2, 2, [0o20000123045], [0]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 22), (1, 13), (1, 39)])
    (imports :=
      [(6, 0o241320020222100320314001240310042140400213130),
       (6, 0o231230020441400430241001320310021340300431140),
       (6, 0o431120030214100420132001110320013440300212240)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA360
