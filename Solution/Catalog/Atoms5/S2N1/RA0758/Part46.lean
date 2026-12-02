/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part16
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part45

/-!
# The refutation of $758_{1316}$, part 46
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 46. -/
def lemmas46 : List CycleCode.ChunkLemma :=
  [⟨5, 0o431100030111000410430001130400011430, 0, 1, 3, 2, [0o00100034152, 0o11100312054,
    0o21100012450, 0o31400050123, 0o41400450123, 0o51400450123, 0o60100001352, 0o61100021350], [0,
    1, 2, 3, 2, 4, 5, 6, 6, 6, 7, 7]⟩,
   ⟨5, 0o313100040111000110340004140300011340, 0, 1, 4, 2, [0o30400050123, 0o70200010542,
    0o100200431502, 0o60300025410, 0o110100214350, 0o120300025104, 0o60100021350, 0o61100001352],
    [0, 1, 2, 1, 3, 4, 5, 3, 6, 3, 7, 7]⟩]

/-- The networks of the lemmas of part 46 are well formed and occur in no representation. -/
theorem dead46 : ∀ p ∈ lemmas46.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 0), (2, 9), (3, 1), (7, 0), (1, 16), (1, 17), (4, 0), (5, 1), (0, 18), (8, 1), (6, 0)])
    (imports :=
      [(6, 0o113340010313100140123004110230044220100314410),
       (6, 0o111440010432100130413001430410032130300314140),
       (5, 0o412300030314000140310002140300043140), (5, 0o321400040431000230410001430100031110),
       (6, 0o211430020324200140431001230410033430100421110),
       (6, 0o311430040324200140431001230410033430100421110),
       (5, 0o313400040123000110310004240300034140), (5, 0o324400040413000230410003130100034110),
       (6, 0o331110040141100410234001320310011440300113140),
       (6, 0o311340040412300130321001140210042220300341140),
       (5, 0o334100040234000420340003440100013310)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
