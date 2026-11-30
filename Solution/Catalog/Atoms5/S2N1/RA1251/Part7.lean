/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1251.Base
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part6

/-!
# The refutation of $1251_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1251

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o132100010224000420130002210200013420, 0, 1, 2, 1, [0o00300005140, 0o10200214503,
    0o20300245103, 0o30100003451, 0o40100030154], [0, 1, 2, 0, 3, 4]⟩,
   ⟨5, 0o132100010223000420130002210400014430, 0, 1, 2, 1, [0o00100004351, 0o50000201435,
    0o60000021435], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (3, 1), (3, 0), (0, 3), (1, 2), (3, 3), (3, 2)])
    (imports :=
      [(4, 0o122000010220000220100002210), (6, 0o144320010212200320311003140220042120300221240),
       (6, 0o441320030421100330122001210220041220300212240),
       (5, 0o312200040132000110320002440100022210), (5, 0o423100030221000220120004210300011240),
       (6, 0o314240040314200140221003120130023210200321420),
       (6, 0o431420030142400410221001320140032210200231320)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1251
