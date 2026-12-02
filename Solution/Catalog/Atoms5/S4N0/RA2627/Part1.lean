/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part0

/-!
# The refutation of $2627_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o414300040434000140430004340200034320, 0, 1, 3, 3, [0o00200042513], [0]⟩,
   ⟨5, 0o431100040143000310330001430100013310, 0, 1, 4, 2, [0o10500543120, 0o20000340215], [0,
    1]⟩,
   ⟨5, 0o413300040444000140330003430200034320, 0, 1, 3, 4, [0o30200142503], [0]⟩,
   ⟨5, 0o413100040314000130110003110300014130, 0, 1, 2, 4, [0o40300035412, 0o50500540231], [0,
    1]⟩,
   ⟨5, 0o443300040341000430110003410300031130, 0, 1, 2, 4, [0o60500540312, 0o70100341250,
    0o100500543012], [0, 1, 2]⟩,
   ⟨5, 0o434300040434000340430004340200034320, 0, 1, 3, 3, [0o110200042513], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)])
    (imports :=
      [(6, 0o333240030114400310144003110320024430300444230),
       (6, 0o312140030413100140413002140310013130300413130),
       (6, 0o431410040131400310314001330310041130200144120),
       (6, 0o334240030113400310134004110320023330400444240),
       (6, 0o421310040341300230143001410310031430100133110),
       (6, 0o423340040114300210143003110310034430100433110),
       (6, 0o421430040343400230131001410430043340100341310),
       (6, 0o443310040341300430143003410310031430200133120),
       (6, 0o432430040433400340143002310310043430100343110),
       (6, 0o333240030314400330144003110320024430300444230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
