/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1230.Base
public import Solution.Catalog.Atoms5.S2N1.RA1230.Part89
public import Solution.Catalog.Atoms5.S2N1.RA1230.Part115

/-!
# The refutation of $1230_{1316}$, part 116
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1230

open Cslib.RelationAlgebra

/-- The lemmas of part 116. -/
def lemmas116 : List CycleCode.ChunkLemma :=
  [⟨5, 0o333200040144000410440004330300023340, 0, 1, 1, 4, [0o00000304125, 0o11200130524,
    0o20500513240, 0o00000204135, 0o11200120534, 0o20500512340], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 116 are well formed and occur in no representation. -/
theorem dead116 : ∀ p ∈ lemmas116.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas89.map (fun l => (l.n, l.code)),
       lemmas115.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (0, 11), (1, 3)])
    (imports :=
      [(6, 0o444130030243100320331003340330014440100411410),
       (6, 0o444430030342300340241003320210032320300441140),
       (6, 0o441410030334300340144001410440033330200143320)])
    (CycleCode.dead_cons dead89 <|
      CycleCode.dead_cons dead115 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1230
