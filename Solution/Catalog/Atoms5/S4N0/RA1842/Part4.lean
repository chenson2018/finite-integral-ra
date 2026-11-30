/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1842.Base
public import Solution.Catalog.Atoms5.S4N0.RA1842.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1842.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1842.Part3

/-!
# The refutation of $1842_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1842

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o413100040212000120110003110100012110, 0, 1, 3, 4, [0o00100023051, 0o10100423051], [0, 0,
    1]⟩,
   ⟨5, 0o311100030141000110210001420300011130, 0, 1, 4, 3, [0o20100203451, 0o30100430251,
    0o40100430251, 0o50100301254], [0, 1, 2, 3]⟩,
   ⟨5, 0o111200010131000110210001320400021140, 0, 1, 3, 3, [0o60300205314, 0o70300045312,
    0o100300005312, 0o110100403251], [0, 1, 2, 2, 3]⟩,
   ⟨5, 0o211100020143000110210001420300013130, 0, 1, 3, 3, [0o120100003150, 0o130100423051,
    0o140300205314, 0o150100423051], [0, 0, 0, 0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (0, 9), (2, 7), (1, 1),
       (2, 8), (2, 9), (2, 10)])
    (imports :=
      [(5, 0o212100020231000120310002330400011140),
       (6, 0o141430010214100420221001120310044230400311140),
       (6, 0o111220010114300110334001130210024320300234130),
       (6, 0o311410030113400110143001110220043420300143230),
       (6, 0o311410030114400110143001110220044420300143230),
       (6, 0o141430010314100430231001120310044330400311140),
       (6, 0o111210010314200130231001120310024330100121110),
       (6, 0o231410020211100320231001120310041330200111120),
       (5, 0o314100030232000120310004330200012120),
       (6, 0o211210020113400110143001110220023420300143230), (4, 0o433000040330000330300003330),
       (6, 0o121110010112200210344001130330012430300124330),
       (6, 0o121210010333100230432001340420023340100112210),
       (6, 0o121410010112200210344001130330042430300124330)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1842
