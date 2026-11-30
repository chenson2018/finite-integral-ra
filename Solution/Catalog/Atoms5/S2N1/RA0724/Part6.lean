/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0724.Base
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part5

/-!
# The refutation of $724_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA724

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o322200040111000210110002110400021130, 0, 1, 1, 2, [0o00300035042, 0o10300025413,
    0o20300025413, 0o30300425103], [0, 1, 2, 3]⟩,
   ⟨5, 0o322400040111000210110002110400031130, 0, 1, 2, 1, [0o40100314052, 0o50100431052], [0,
    1]⟩,
   ⟨5, 0o324400040111000210110003110400031130, 0, 1, 1, 3, [0o60300005043, 0o70000403215,
    0o100300015243, 0o110300315042, 0o60100003251], [0, 1, 2, 3, 4, 4]⟩,
   ⟨5, 0o114100010433000130110003410400014130, 0, 1, 1, 2, [0o120300025134, 0o130000301425], [0,
    1]⟩,
   ⟨5, 0o313100040133000110410004430200014120, 0, 1, 1, 2, [0o140200012534, 0o150200012534,
    0o160200201534, 0o170100124350], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (1, 1), (2, 6), (2, 5), (2, 7), (2, 9),
       (2, 8), (2, 10), (2, 11), (2, 12), (2, 13)])
    (imports :=
      [(5, 0o314100040144000110210003320200013120),
       (6, 0o112310010321100140223002220230041220100114410),
       (6, 0o112310010321100140423002230230041220100114410),
       (6, 0o242230020411100330214002120410021130100413110),
       (6, 0o141410010241100320422001330210031220400112130),
       (6, 0o324420040113100210411003130210034120300211140), (4, 0o131000010310000440300001140),
       (6, 0o432430030113100410113002110110034110400414130),
       (6, 0o311310040413100130134001110210044420300113140),
       (6, 0o111410010443100130114001310310034140200113120),
       (6, 0o113410010313100140223004120430034230100114410),
       (6, 0o331410040311100440312001140110031110400112130),
       (6, 0o211410020324400140111001210110033110400131130),
       (6, 0o211410020324400140411001230110033110400131130),
       (6, 0o144110010214100320244003120210013320400113130),
       (6, 0o344220040114100310331003140230023420100211410)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA724
