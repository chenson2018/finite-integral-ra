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

/-!
# The refutation of $374_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA374

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨6, 0o111140010123400110141001210430014330100331410, 0, 1, 1, 2, [0o00300006150,
    0o10100001460, 0o20200001650], [0, 1, 2, 0, 1, 2, 0, 2]⟩,
   ⟨6, 0o111410010214300120134001110340033440100143310, 0, 1, 2, 1, [0o00300006051,
    0o10100000461, 0o20200000651], [0, 1, 2, 0, 2]⟩,
   ⟨6, 0o111410010124300110144001210340033340100143310, 0, 1, 2, 1, [0o00300006051,
    0o10100000461, 0o20200000651], [0, 1, 2, 0, 1, 2, 0, 2]⟩,
   ⟨6, 0o111310010124300110144001210340043340100143310, 0, 1, 2, 1, [0o20300006315,
    0o10100000461, 0o20300006415, 0o00300006015, 0o30200040631], [0, 1, 2, 1, 3, 4]⟩,
   ⟨6, 0o121340010114400210143001110430043330100334410, 0, 1, 1, 2, [0o10100001560,
    0o30200051640], [0, 0, 1]⟩,
   ⟨6, 0o111440010123400110144001210430034330100333410, 0, 1, 1, 2, [0o10100001460,
    0o30200041630], [0, 0, 0, 0, 1]⟩,
   ⟨6, 0o433130030214200420111004110410013130400421130, 0, 1, 4, 2, [0o10200000642], [0, 0]⟩,
   ⟨6, 0o122340010114400210143002110430043330100334410, 0, 1, 1, 2, [0o10100001560,
    0o30200051640], [0, 0, 1]⟩,
   ⟨6, 0o433130030214200420141004110410013330400421130, 0, 1, 4, 2, [0o10200000642], [0]⟩,
   ⟨6, 0o214210020214200120411003130410023130400121130, 0, 1, 4, 2, [0o10200000642], [0, 0, 0, 0,
    0, 0]⟩,
   ⟨6, 0o423110030424300230241004220340013340100141310, 0, 1, 2, 1, [0o10100000461], [0, 0]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (0, 0), (1, 1)])
    (imports :=
      [(4, 0o211000020110000110400001130), (4, 0o421000030240000220100001310),
       (4, 0o211000020410000130400001130), (5, 0o341400040231000320410001430400031130)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA374
