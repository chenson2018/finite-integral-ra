/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part27

/-!
# The refutation of $2630_{3013}$, part 28
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 28. -/
def lemmas28 : List CycleCode.ChunkLemma :=
  [⟨6, 0o344220030224400420241004220110024410200241120, 0, 1, 4, 1, [0o00404560213,
    0o10606520413, 0o20103521460, 0o30606120345, 0o40606302145, 0o50500623415, 0o60001452036,
    0o70100342561, 0o100500642351], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 28 are well formed and occur in no representation. -/
theorem dead28 : ∀ p ∈ lemmas28.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 4), (1, 1), (2, 2), (2, 1), (2, 0), (0, 1), (1, 0), (2, 3), (0, 0)])
    (imports :=
      [(7, 0o324242030124240210421204240121024210120421210402421240),
       (7, 0o324212030423240240121204210421023240420121240402421240),
       (7, 0o424221040423420240122104210412023240240242120401212440),
       (7, 0o134331010124420310122404210142034210240342420301242430),
       (7, 0o343141030124240410124203210124014210420424240301424230),
       (7, 0o411422040334140130221401320244044220430211440202444320),
       (7, 0o421241040324230230424101240123024210140424210401313440),
       (7, 0o141242010224440420234401220431024340120444310102441210),
       (7, 0o441122040434410440223401320241014220440243440202141420)])
    (CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
