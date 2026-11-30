/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2937.Base
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part5

/-!
# The refutation of $2937_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2937

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o113300010442000140320003430300032230, 0, 1, 4, 4, [0o00100013254, 0o10100004150,
    0o20100013254, 0o30100013254, 0o40100013254], [0, 1, 2, 1, 3, 1, 4, 1]⟩,
   ⟨5, 0o143300010133000410420003340300033230, 0, 1, 4, 4, [0o50100104253, 0o60100012453,
    0o10100004150, 0o10100003150, 0o70100102453, 0o100100012453], [0, 1, 2, 3, 3, 2, 4, 5, 2, 3,
    3, 2]⟩,
   ⟨5, 0o113300010442000140420003440300032230, 0, 1, 4, 4, [0o110100321054, 0o10100004150,
    0o120100321054, 0o120100231054], [0, 1, 2, 1, 3, 1]⟩,
   ⟨5, 0o331100030344000330440001440400014440, 0, 1, 3, 4, [0o130200302514, 0o140300325410,
    0o130200203514, 0o140300235410, 0o150100032451, 0o10100004352], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
       (1, 10), (1, 12), (1, 11)])
    (imports :=
      [(6, 0o322430030434300240411002340110044110200331120), (4, 0o343000030430000440400003340),
       (6, 0o322430030434300240431002340110044310200331120),
       (6, 0o322430030434300240411002340210044120200331120),
       (6, 0o322430030434300240431002340210044320200331120),
       (6, 0o334430030324300330411004240110044110200331120),
       (6, 0o323430030434300240411003340210044120200331120),
       (6, 0o343430030234300420431003340110044310200331120),
       (6, 0o323430030434300240431003340210044320200331120),
       (6, 0o442110040421100440343002230430011440200113320),
       (6, 0o442310040421100440343002230430031440200113320),
       (6, 0o434430040434100340143004310420044440100313210),
       (6, 0o343440030134400410443003340110044410400443140),
       (6, 0o441340040334400430344001330210034420400444140)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2937
