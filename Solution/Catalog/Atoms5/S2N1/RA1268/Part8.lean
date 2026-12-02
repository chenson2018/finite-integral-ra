/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1268.Base
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part7

/-!
# The refutation of $1268_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1268

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨5, 0o322200040232000220320002440400022230, 0, 1, 4, 2, [0o00500530214, 0o10500543012], [0,
    1]⟩,
   ⟨5, 0o222300020221000220210002220300041140, 0, 1, 2, 2, [0o20100342150, 0o30400153204,
    0o40400352410, 0o40400253410], [0, 1, 2, 3]⟩,
   ⟨5, 0o222300020223000220310002240200044120, 0, 1, 2, 2, [0o50500521430], [0]⟩,
   ⟨5, 0o222200020222000220220002220400022230, 0, 1, 1, 2, [0o60100432051, 0o70100403152,
    0o70100304152, 0o70100204153], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (2, 0), (0, 1), (1, 0), (2, 2), (2, 3), (2, 4), (2, 5)])
    (imports :=
      [(6, 0o131240010223400420232001220320024440200332220),
       (6, 0o223220020322200240232004220320022440400222230),
       (6, 0o222310020222300220231002220230042420200141420),
       (6, 0o222320020442300230212002320120042110400242230),
       (6, 0o422210030422200230221002220230022220300121440),
       (6, 0o322220040322100240222002220230022220300212440),
       (6, 0o222320020223200220232002220130044410200222420),
       (6, 0o222420020231200220232002420220031420400222230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1268
