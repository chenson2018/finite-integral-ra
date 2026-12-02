/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part8

/-!
# The refutation of $2690_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨7, 0o443122040341430430224303420234011220340244330202334420, 0, 1, 4, 4, [0o00607631240,
    0o10503704612], [0, 1]⟩,
   ⟨7, 0o144422010212430420323404130334042230140243310202344420, 0, 1, 4, 4, [0o20205026714,
    0o30202146705], [0, 1]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 18), (0, 20), (0, 3), (0, 21)])
    (imports :=
      [(7, 0o324224030321420230322404230342021230240242420304242430),
       (7, 0o242332020424420440322402230442034240210342420302242130),
       (7, 0o321242030424240240421201240324024230420421240302424230),
       (7, 0o124242010324240230424204240421024240420424240302421230)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
