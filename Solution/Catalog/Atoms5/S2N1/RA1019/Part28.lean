/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part25
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part27

/-!
# The refutation of $1019_{1316}$, part 28
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 28. -/
def lemmas28 : List CycleCode.ChunkLemma :=
  [⟨6, 0o211220020112200110413001130410022130200224120, 0, 1, 1, 1, [0o00300006240,
    0o00300006250, 0o10303156402, 0o00300006341, 0o00300006351, 0o11302056413, 0o20400063204], [0,
    0, 1, 2, 3, 3, 4, 5, 6]⟩,
   ⟨6, 0o143340010322100340112004210210042120400312130, 0, 1, 3, 4, [0o30505624310,
    0o40501653402, 0o50300006504, 0o60402563014, 0o70300006504], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o211320020413200130241001120430044330100221410, 0, 1, 4, 1, [0o00100005462,
    0o100301206534, 0o110001023456, 0o120001430256, 0o130300006214, 0o130200000631], [0, 1, 2, 3,
    4, 5, 5]⟩,
   ⟨6, 0o211440020331100140231001420310031440200311120, 0, 1, 4, 1, [0o00300006532,
    0o140606325014, 0o150403261504], [0, 1, 2]⟩,
   ⟨6, 0o213410020134100110423004430120033210100114210, 0, 1, 1, 3, [0o160400065403,
    0o50100004160, 0o170105312460, 0o130100000364], [0, 1, 2, 3]⟩,
   ⟨6, 0o233140020311400440231004120310011440200331120, 0, 1, 1, 1, [0o201205431602,
    0o200203250614, 0o130200002640], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 28 are well formed and occur in no representation. -/
theorem dead28 : ∀ p ∈ lemmas28.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (4, 0), (0, 3), (4, 1), (4, 2), (1, 1), (4, 3), (1, 2), (4, 5), (4, 6), (4, 4),
       (1, 0), (4, 7), (4, 8), (2, 1), (4, 9), (4, 10)])
    (imports :=
      [(4, 0o211000020110000110200001120),
       (7, 0o114134010212230120322103140412012230210422120103412110),
       (5, 0o341100040431000330110001410200011120),
       (7, 0o231434020133440410212101420321034140120432210403311230),
       (7, 0o341242040211430320414301130421021130120333210102441210),
       (4, 0o441000030410000330100001110),
       (7, 0o441122030244310320144301310214013320310243140202143120),
       (4, 0o443000030410000330100004110),
       (7, 0o311434040321210140421201230321031240120421210303121240),
       (7, 0o133441010412240430211204120312032140240321120101322310),
       (7, 0o431341030421240430121201210424041230120321210401323230),
       (4, 0o411000030410000130400001130),
       (7, 0o221314020211340220113401110442041130210144320103332110),
       (7, 0o223114020231140220143404410321011340420114230103331210),
       (5, 0o221100020211000220110001110400011130),
       (7, 0o143221010241430320134104310432021430210233420101412110),
       (7, 0o241434020414310330421201130123033210120441210103124210)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
