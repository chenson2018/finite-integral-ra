/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0374.Base
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part6

/-!
# The refutation of $374_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA374

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o411100030431000130210001420100011110, 0, 1, 4, 4, [0o00100410253, 0o10100021453,
    0o20100024153], [0, 1, 2]⟩,
   ⟨5, 0o311100040433000130210001420100014110, 0, 1, 4, 4, [0o30000410235, 0o40400052134,
    0o50100102453], [0, 1, 2]⟩,
   ⟨5, 0o411100030433000130210001420100014110, 0, 1, 4, 4, [0o20000410235, 0o50000201435,
    0o60100410253], [0, 1, 2]⟩,
   ⟨5, 0o421100030433000230210001420100014110, 0, 1, 4, 4, [0o70100324051, 0o100000204135,
    0o110100324051], [0, 1, 2]⟩,
   ⟨5, 0o114100010241000120340003340100011310, 0, 1, 2, 1, [0o120300005041, 0o130400354120,
    0o140200000541], [0, 1, 2]⟩,
   ⟨5, 0o142100010411000330440002130400011330, 0, 1, 4, 2, [0o150200421503], [0]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (3, 1), (3, 2), (3, 3), (1, 1), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (2, 0),
       (3, 9), (0, 0), (3, 10)])
    (imports :=
      [(6, 0o111140010123400110141001210430014330100331410),
       (6, 0o111410010214300120134001110340033440100143310),
       (6, 0o111410010124300110144001210340033340100143310),
       (6, 0o111310010124300110144001210340043340100143310),
       (5, 0o341400040231000320410001430400031130),
       (6, 0o121340010114400210143001110430043330100334410),
       (6, 0o111440010123400110144001210430034330100333410),
       (6, 0o433130030214200420111004110410013130400421130),
       (6, 0o122340010114400210143002110430043330100334410),
       (6, 0o433130030214200420141004110410013330400421130), (4, 0o211000020110000110400001130),
       (6, 0o214210020214200120411003130410023130400121130), (4, 0o211000020410000130400001130),
       (6, 0o423110030424300230241004220340013340100141310)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA374
