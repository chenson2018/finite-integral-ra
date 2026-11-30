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

/-!
# The refutation of $1226_{1316}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1226

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨6, 0o441110030411100330421001130110011210400111130, 0, 1, 3, 1, [0o00300006102,
    0o00300006104, 0o00100004261], [0, 0, 0, 1, 2, 2, 1, 2, 2]⟩,
   ⟨6, 0o411110030214400120411001130110013110400131130, 0, 1, 3, 1, [0o00300006102,
    0o00300006103, 0o00300006105, 0o00100005261], [0, 0, 1, 1, 2, 2, 3]⟩,
   ⟨6, 0o441110030411100330411001130110011110400111130, 0, 1, 3, 1, [0o00300006102,
    0o00300006103, 0o00300006104, 0o00100004261], [0, 1, 2, 3, 3]⟩,
   ⟨6, 0o334210040411100430141003110110021310400111130, 0, 1, 3, 1, [0o00300006102,
    0o00300006104, 0o00100004261], [0, 1, 1, 1, 1, 2, 2]⟩,
   ⟨6, 0o214330020413300130111003110110044110400441130, 0, 1, 3, 1, [0o00300006102,
    0o00300006103, 0o00100003261], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
   ⟨6, 0o322140040311400240121002110410011230400331130, 0, 1, 1, 1, [0o00300006451,
    0o10100001462], [0, 1, 1]⟩,
   ⟨6, 0o322340040311400240121002110410041230400331130, 0, 1, 1, 1, [0o00000004106,
    0o20200052641, 0o10100001462], [0, 0, 1, 2, 1, 2]⟩,
   ⟨6, 0o432140030311400440121002110410011230400331130, 0, 1, 1, 1, [0o00000004106,
    0o10100001462], [0, 1, 1]⟩,
   ⟨6, 0o332140040311400440121002110410011230400331130, 0, 1, 1, 1, [0o00300006451,
    0o10100001462], [0, 1, 1]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 1), (0, 2)])
    (imports :=
      [(4, 0o141000010410000330100001110), (5, 0o331100040113000410310001140100014110),
       (5, 0o223300020114000210410004130100043110)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1226
