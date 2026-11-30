/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part17
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part18
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part19
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part20
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part21

/-!
# The refutation of $1854_{3013}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211300020132000110310001330100032110, 0, 1, 4, 4, [0o00400050432, 0o10000340215,
    0o20100340251, 0o30100043250], [0, 1, 2, 3]⟩,
   ⟨5, 0o324400030244000220440004440300044430, 0, 1, 1, 3, [0o40100043250], [0]⟩,
   ⟨5, 0o443300040443000440330003430100033310, 0, 1, 2, 3, [0o50200420513], [0]⟩,
   ⟨5, 0o311100030432000140320001330200012220, 0, 1, 3, 3, [0o60100321054, 0o70100321054,
    0o100100321054, 0o110100231054, 0o120100231054, 0o130100231054, 0o140100231054,
    0o150100321054, 0o160100321054, 0o170100321054], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
   ⟨5, 0o443400040443000440430003440400043340, 0, 1, 2, 2, [0o200000041325, 0o200000041235,
    0o210000320145, 0o220000324015], [0, 1, 2, 3]⟩,
   ⟨5, 0o444200040144000410440004440200024420, 0, 1, 3, 2, [0o230000341205, 0o40400050132], [0,
    1, 1]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (3, 0), (5, 0), (4, 0), (4, 1), (5, 26), (5, 47), (5, 49), (5, 51), (1, 15),
       (3, 14), (3, 15), (3, 16), (5, 48), (5, 50), (5, 52), (5, 57), (0, 19), (0, 25), (5, 61)])
    (imports :=
      [(5, 0o431300040321000330210001220100031110),
       (6, 0o221310020311400230114001110330031130400144340),
       (6, 0o221430020314100230141001110330044430400311340),
       (5, 0o214300020142000110410004440400032140), (5, 0o324400030244000220440004440100044410),
       (6, 0o432340040323400330213002220310033130400443140),
       (6, 0o432230040321100330231002220310021330100311110),
       (6, 0o432230040321100330231002220310021330200311120),
       (6, 0o432230040321100330231002220310021330300311130),
       (6, 0o432210040321300330231002220310021330100131110),
       (6, 0o432210040321300330231002220310021330200131120),
       (6, 0o432210040321300330231002220310021330300131130),
       (6, 0o432210040321300330231002220310021330400131140),
       (6, 0o432230040322100330231002220310022330100311110),
       (6, 0o432230040322100330231002220310022330200311120),
       (6, 0o432230040322100330231002220310022330300311130),
       (6, 0o443320040344200430442003440420034440100222210),
       (6, 0o434420040344200330442004440320044430100222210),
       (6, 0o443420040434200440432003340420044340200222220),
       (6, 0o441410040442200440422001440410042240300122130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
