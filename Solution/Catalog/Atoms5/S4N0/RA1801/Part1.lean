/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1801.Base
public import Solution.Catalog.Atoms5.S4N0.RA1801.Part0

/-!
# The refutation of $1801_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1801

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o444100040234000420220004320300014230, 0, 1, 4, 1, [0o00400052143, 0o10000042315], [0,
    1]⟩,
   ⟨5, 0o323300030322000230220003220100032210, 0, 1, 2, 3, [0o20100432051, 0o30500514023], [0,
    1]⟩,
   ⟨5, 0o333200030222000320410003240300022130, 0, 1, 3, 4, [0o40400054312, 0o50100134052], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(6, 0o423140040214300220242003120430014440400432340),
       (6, 0o124340010444200240224004420320034230100424210),
       (6, 0o323230030323200230212003220210023120300322130),
       (6, 0o322310030312200230323002130220032220300123230),
       (6, 0o322310030314200230333002130220034320400123240),
       (6, 0o233440020322200330213003220310042130300423130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1801
