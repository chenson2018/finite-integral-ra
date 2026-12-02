/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part9

/-!
# The refutation of $1175_{1316}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨5, 0o322400040223000220310002240200034120, 0, 1, 2, 2, [0o00500524013, 0o10400053140], [0,
    1]⟩,
   ⟨5, 0o114200010423000130240003220200024320, 0, 1, 2, 2, [0o10400053120, 0o20200320514,
    0o30100130254], [0, 1, 2]⟩,
   ⟨6, 0o142230010413200330241002120240024320200421320, 0, 1, 2, 2, [0o40003402156,
    0o50300256014, 0o60500650312, 0o70100120564], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (0, 2), (4, 1), (2, 7), (4, 4), (2, 5), (3, 2), (1, 9)])
    (imports :=
      [(6, 0o142230010213200320423002130240024220200424320),
       (5, 0o222200020243000220220002320400024230),
       (6, 0o434210030432100430222003420220022220300112240),
       (6, 0o222230020344100240322002340310023240400412130),
       (7, 0o312433040213140120324202140222034220220413220404322230),
       (6, 0o234210020432100430222003420220022220400112230),
       (6, 0o221240020342200240123001310420022230200324220),
       (6, 0o222240020423100230422002230410024230300312140)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
