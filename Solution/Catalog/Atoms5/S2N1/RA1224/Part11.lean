/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1224.Base
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part10

/-!
# The refutation of $1224_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1224

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o411100030114000110110001110400013130, 0, 1, 1, 4, [0o00300005420, 0o10200103524,
    0o20200103524, 0o30100004251], [0, 1, 2, 3]⟩,
   ⟨5, 0o331100040113000410310001140100014110, 0, 1, 2, 2, [0o40100004150, 0o50100321054,
    0o60100321054, 0o60100230154, 0o70100003152], [0, 1, 0, 2, 0, 3, 0, 4, 4]⟩,
   ⟨5, 0o311400040121000110410001230400031130, 0, 1, 1, 1, [0o20100401352, 0o100100041352,
    0o110100031452], [0, 1, 2]⟩,
   ⟨5, 0o113100010411000130110004110100011110, 0, 1, 3, 1, [0o120100314250, 0o130400154032,
    0o130400352014, 0o140100043251, 0o150400352014, 0o160200320514, 0o170400352014], [0, 1, 2, 3,
    4, 5, 6]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 0), (2, 1), (0, 0), (1, 1), (2, 2), (2, 3), (0, 3), (2, 5), (2, 4), (2, 6),
       (2, 7), (2, 10), (2, 8), (2, 9), (2, 11)])
    (imports :=
      [(4, 0o111000010110000110100001110), (6, 0o413110030311100140113004110310011140100114110),
       (6, 0o413110030311100140213004120310011140100114110),
       (5, 0o111300010141000110410001330400041130), (4, 0o121000010210000220200001120),
       (6, 0o113240010312400140121004110210022220300331140),
       (6, 0o113440010312400140121004110210032220300331140),
       (5, 0o412100030141000110240002320300011340),
       (6, 0o331110040133100410213001420310014140100114110),
       (6, 0o133110010244100420113004310310013140100114110),
       (6, 0o114110010411100130111003110110011110400111130),
       (6, 0o141110010341100340111001310110011110400111130),
       (6, 0o111310010114300110411001130410043130100141110),
       (6, 0o441110030341100340111001310110011110400111130),
       (6, 0o414110030141100110311003340120011110400111230),
       (6, 0o441110030341300340111001310110011110400141130)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1224
