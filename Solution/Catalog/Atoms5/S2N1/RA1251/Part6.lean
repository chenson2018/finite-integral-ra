/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1251.Base
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part5

/-!
# The refutation of $1251_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1251

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨6, 0o441320030421100330122001210220041220300212240, 0, 1, 1, 3, [0o00100003260,
    0o10100042061, 0o20000042016, 0o30100035260, 0o40100023065, 0o50200053610, 0o60100003261], [0,
    0, 0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 3, 4, 6, 6, 6, 6]⟩,
   ⟨6, 0o144320010212200320311003140220042120300221240, 0, 1, 1, 3, [0o00100004260,
    0o50200052610, 0o30100025460, 0o40100042065, 0o10100034061, 0o60100004261, 0o20000034016], [0,
    0, 0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 5, 5]⟩,
   ⟨6, 0o431420030142400410221001320140032210200231320, 0, 1, 2, 1, [0o00300006130,
    0o60300006153, 0o30100004361, 0o40100030164, 0o30200015630, 0o70100040163, 0o100000040156,
    0o110100340165, 0o120200004651, 0o70000051036, 0o50000040156], [0, 1, 0, 1, 2, 2, 2, 3, 3, 3,
    4, 5, 5, 4, 6, 7, 0, 8, 0, 1, 0, 1, 9, 10, 8, 2, 2, 2, 3, 3, 3]⟩,
   ⟨6, 0o314240040314200140221003120130023210200321420, 0, 1, 2, 1, [0o00300006130,
    0o120200005641, 0o60300006143, 0o70000041036, 0o30100005361, 0o40100030165, 0o50000050146],
    [0, 0, 0, 1, 2, 2, 3, 4, 5, 6, 4, 5, 1, 4, 5]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (3, 3), (3, 4), (0, 3), (3, 1), (0, 5), (1, 0), (3, 2), (3, 5), (2, 22), (1, 1)])
    (imports :=
      [(4, 0o122000010220000220100002210), (5, 0o213100020222000120140004210300012340),
       (5, 0o211400020222000120410001230400032130), (5, 0o312200040132000110320002440100022210),
       (5, 0o123100010223000220120004210300014240), (5, 0o423200030222000220310004240300022140),
       (4, 0o132000010320000440300002240), (5, 0o423100030221000220120004210300011240),
       (5, 0o423400030222000220310004240300032140),
       (6, 0o112440010424300130222002220130033210300342440), (4, 0o232000020310000440400002130)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1251
