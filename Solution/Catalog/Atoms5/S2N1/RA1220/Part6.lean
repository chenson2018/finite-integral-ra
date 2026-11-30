/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1220.Base
public import Solution.Catalog.Atoms5.S2N1.RA1220.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1220.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1220.Part5

/-!
# The refutation of $1220_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1220

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o411100030111000110110001110400011130, 0, 1, 2, 1, [0o00200432510, 0o10300105243,
    0o20100014250], [0, 1, 2, 2]⟩,
   ⟨5, 0o134100010411000430110003110100011110, 0, 1, 3, 1, [0o30500502143, 0o40400352041], [0,
    1]⟩,
   ⟨5, 0o334100040411000430110003110100011110, 0, 1, 3, 1, [0o50100143250, 0o60300015432,
    0o40100342150, 0o70300105432], [0, 1, 2, 3]⟩,
   ⟨5, 0o143100010341000340110004310100011110, 0, 1, 2, 4, [0o100100304152, 0o110300005243,
    0o110200004521], [0, 1, 2, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (0, 0), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (1, 2)])
    (imports :=
      [(6, 0o414110030141100110311003340120011110400111230),
       (6, 0o411110030211100120344001140110011310400113130),
       (5, 0o111400010141000110410001330200031120),
       (6, 0o411110030111100110143001110310011340100114110),
       (6, 0o441110030342100340141001310110012310400111130),
       (6, 0o311110040331100140411001430110011110400111130),
       (6, 0o131110010131100410211001420330011140400111430),
       (6, 0o113110010311100140233004120330011440400114430),
       (6, 0o114430010112100110324003140310032240200413120), (4, 0o243000020340000340100004310)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1220
