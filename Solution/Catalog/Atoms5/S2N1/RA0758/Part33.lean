/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part28
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part32

/-!
# The refutation of $758_{1316}$, part 33
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 33. -/
def lemmas33 : List CycleCode.ChunkLemma :=
  [⟨5, 0o134200010314000440310003140100023110, 0, 1, 2, 2, [0o01400051423, 0o10000341025], [0,
    1]⟩,
   ⟨5, 0o324400040413000230410003130100034110, 0, 1, 2, 2, [0o20500523041, 0o30000042135,
    0o40500523041], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 33 are well formed and occur in no representation. -/
theorem dead33 : ∀ p ∈ lemmas33.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (3, 0), (0, 82), (3, 6), (2, 1)])
    (imports :=
      [(5, 0o213400020431000130410004430300031140),
       (6, 0o114340010423400130142003210120044310300332240),
       (6, 0o222120020312400240341002140310012340400231130),
       (6, 0o311420040243100120434001330120034410300213240),
       (6, 0o342320040312400340341002140310042340400231130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
