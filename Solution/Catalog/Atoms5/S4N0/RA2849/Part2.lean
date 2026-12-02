/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part1

/-!
# The refutation of $2849_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o142320010333300430323002330230033220200233320, 0, 1, 1, 4, [0o00200532614,
    0o10200532614, 0o20300536214, 0o30100312564, 0o40100312564], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o432230040433400340243002320320023430200343220, 0, 1, 4, 4, [0o50000503216,
    0o60000504316, 0o70300506342], [0, 1, 2]⟩,
   ⟨6, 0o142320010333300430323002330230033220300233330, 0, 1, 1, 4, [0o00200532614,
    0o10200532614, 0o20300536214, 0o30100312564, 0o40100312564], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o142430010333300430332002330320043330200332220, 0, 1, 4, 1, [0o00200532604,
    0o10200532604, 0o20300536204, 0o30100302564, 0o40100302564], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o142230010333300430332002330320023330100332210, 0, 1, 4, 1, [0o00200532604,
    0o10200532604, 0o20300536204, 0o30100302564, 0o40100302564], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o142430010333300430332002330320043330100332210, 0, 1, 4, 1, [0o00200532604,
    0o10200532604, 0o20300536204, 0o30100302564, 0o40100302564], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 0), (0, 1), (0, 4), (0, 20), (1, 3)])
    (imports :=
      [(6, 0o421310040332300230323001330420032240300133230),
       (6, 0o422310040332300230323002330420032240300133230),
       (6, 0o442310040332300430342002330230032420300132330),
       (6, 0o234430020234300320243004320110044410200333120),
       (6, 0o234430020234300320243004320110044410400333140),
       (6, 0o332240030322400330241002220310022430400441140),
       (6, 0o343240030432400440431003340410022340400441140),
       (6, 0o343420030434200440124003310420044240300224230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
