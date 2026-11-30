/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0378.Base
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part7

/-!
# The refutation of $378_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA378

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨5, 0o213100020141000110420004330400011230, 0, 1, 1, 2, [0o00300045032, 0o10000043025,
    0o20100423150, 0o30100243150], [0, 1, 2, 3]⟩,
   ⟨5, 0o114200010242000120410003330400022130, 0, 1, 4, 2, [0o40200134502, 0o50200210534], [0,
    1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (2, 1), (2, 0), (2, 2), (2, 3)])
    (imports :=
      [(5, 0o112100010122000110120002210100012210), (5, 0o211200020112000110210001120200022120),
       (6, 0o123310010142200210421004330240042220100121310),
       (6, 0o114220010232100120431003430240022420100211310),
       (6, 0o332430040122200410221002220340032240100421310),
       (6, 0o413210030423300130422004230240024220100142310)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA378
