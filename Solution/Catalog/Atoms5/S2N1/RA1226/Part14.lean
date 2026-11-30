/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1226.Base
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part13

/-!
# The refutation of $1226_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1226

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨5, 0o411100030111000110110001110400011130, 0, 1, 1, 2, [0o00300435210, 0o10400251043,
    0o20100004250, 0o20100003250], [0, 1, 2, 3, 2]⟩,
   ⟨5, 0o411100030141000110110001310400011130, 0, 1, 3, 1, [0o20300005102, 0o20300005104,
    0o20100004251], [0, 1, 1, 2]⟩,
   ⟨5, 0o334100040411000430110003110100011110, 0, 1, 3, 1, [0o30100324150, 0o00100324150,
    0o40100432150, 0o50500541032], [0, 1, 2, 3]⟩,
   ⟨5, 0o223400020141000210110004310400031130, 0, 1, 3, 1, [0o20300005102, 0o60100043251,
    0o70100413250, 0o100100413250], [0, 0, 1, 2, 3]⟩,
   ⟨5, 0o324400040141000210110003310400031130, 0, 1, 3, 1, [0o20300005102, 0o110300005132,
    0o120100413250], [0, 1, 1, 2]⟩,
   ⟨5, 0o323400040141000210110004310400031130, 0, 1, 3, 1, [0o20300005102, 0o110300005132,
    0o130100413250], [0, 0, 1, 1, 2]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (3, 1), (2, 0), (3, 2), (3, 3), (3, 4), (0, 2), (3, 5), (3, 6), (1, 1), (3, 7),
       (3, 8)])
    (imports :=
      [(6, 0o441110030411100330421001130110011210400111130),
       (6, 0o411110030214400120411001130110013110400131130), (4, 0o141000010410000330100001110),
       (6, 0o441110030411100330411001130110011110400111130),
       (6, 0o334210040411100430141003110110021310400111130),
       (6, 0o214330020413300130111003110110044110400441130),
       (5, 0o223300020114000210410004130100043110),
       (6, 0o322140040311400240121002110410011230400331130),
       (6, 0o322340040311400240121002110410041230400331130),
       (5, 0o331100040113000410310001140100014110),
       (6, 0o432140030311400440121002110410011230400331130),
       (6, 0o332140040311400440121002110410011230400331130)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1226
