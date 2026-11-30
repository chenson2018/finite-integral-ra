/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1864.Base
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part2

/-!
# The refutation of $1864_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1864

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211100020311000130110001110100011110, 0, 1, 2, 4, [0o00500532140, 0o10300105234,
    0o20300205431], [0, 1, 2]⟩,
   ⟨5, 0o432100040111000310110002110100011110, 0, 1, 3, 2, [0o22100124053, 0o32500541230,
    0o33500543210], [0, 1, 2]⟩,
   ⟨5, 0o413100040141000110110003410100011110, 0, 1, 2, 4, [0o40200043512, 0o50300205314,
    0o60500502341, 0o70300205314, 0o100300205341, 0o110300205341], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 2), (1, 1), (0, 2), (0, 4), (1, 4), (1, 6), (1, 5), (1, 7), (1, 8)])
    (imports :=
      [(6, 0o114120010312100130111004110110012110100211110),
       (6, 0o141110010211100420113001110310011130200113120),
       (6, 0o131310010211100320134001110210031320100114110),
       (6, 0o331420030324100330111001210110044110100211110),
       (6, 0o112110010413100140341002130410013440100111110),
       (6, 0o111110010211100120343001130440011440300113430),
       (6, 0o213440020111100110111003110440041140300411430),
       (6, 0o111110010211100120443001140440011440300113430),
       (6, 0o111110010211100120444001140440011440300114430),
       (6, 0o131110010211100320444001140440011440300114430)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1864
