/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part14
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part22
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part24
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part25

/-!
# The refutation of $1267_{1316}$, part 26
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 26. -/
def lemmas26 : List CycleCode.ChunkLemma :=
  [⟨6, 0o322440040224200220232002220130033410200322420, 0, 1, 2, 2, [0o00300406315,
    0o10504630215, 0o20300006430, 0o30100310564, 0o40000143526], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o221240020233200220123001410320024240200324220, 0, 1, 2, 2, [0o50402365041,
    0o20300006531, 0o60400064302, 0o70102130564, 0o100400163420], [0, 1, 2, 2, 1, 3, 4, 4]⟩,
   ⟨6, 0o242330020322200340232002220320042440300422240, 0, 1, 4, 2, [0o110100125460,
    0o120105431260, 0o20300006542, 0o130300346521], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 26 are well formed and occur in no representation. -/
theorem dead26 : ∀ p ∈ lemmas26.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 0), (5, 3), (3, 0), (4, 2), (8, 0), (2, 3), (0, 2), (8, 4), (7, 0), (1, 6), (8, 16),
       (1, 3)])
    (imports :=
      [(6, 0o232440020222300420321002240320032240300341240),
       (7, 0o322244040321240240223202220423021230120324210303324240),
       (4, 0o222000020220000220200002220), (6, 0o322220040232300220322002440230022220400242430),
       (7, 0o222342020343120240242302320222044320230312220402242430),
       (7, 0o121243010423220230422201230422024230220322220304222240),
       (5, 0o222300020223000220310002240200044120),
       (7, 0o312144040222240120322202240322012240320322240303322240),
       (6, 0o224420020323200240213003220320034140200224220),
       (6, 0o442230030221200320213002220320021140300424240),
       (7, 0o243243020322320340321204240423022230120341210304224240),
       (6, 0o423230030222200220322004240230022220300422440)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
