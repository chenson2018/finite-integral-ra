/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1864.Base
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part5

/-!
# The refutation of $1864_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1864

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o312100030111000110110002110400011140, 0, 1, 3, 4, [0o00400051302, 0o10100023054,
    0o15100023054, 0o10100024053, 0o20300215340, 0o30100320154, 0o40300105342], [0, 1, 2, 3, 4, 5,
    6]⟩,
   ⟨5, 0o311100030211000120430001140100011310, 0, 1, 3, 1, [0o10100014053, 0o15100014053,
    0o50500502431, 0o60500520134, 0o10100013054, 0o15100013054, 0o70400152340], [0, 1, 2, 3, 4, 5,
    0, 6]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 2), (1, 0), (2, 3), (4, 0), (0, 3), (4, 3), (4, 1), (4, 2)])
    (imports :=
      [(5, 0o413100040141000110110003410100011110), (5, 0o111100010113000110310001130200013120),
       (6, 0o111110010412400140223001120310012230100143110),
       (6, 0o111130010112100110431001140420012340100311210),
       (6, 0o441210040311100430142001110310021430100112110),
       (6, 0o324410030311100230124004110310041230100114110),
       (6, 0o331110030342100330111001410110012110300111130),
       (6, 0o141110010322300430213001220310012130100133110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1864
