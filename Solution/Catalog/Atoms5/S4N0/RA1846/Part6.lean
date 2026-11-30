/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1846.Base
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part5

/-!
# The refutation of $1846_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1846

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o112100010142000110210002420100012110, 0, 1, 4, 4, [0o00300305142, 0o10100143052,
    0o20100004150, 0o20100002150], [0, 1, 2, 3, 2]⟩,
   ⟨5, 0o211100020413000140210001120100013110, 0, 1, 4, 4, [0o21100003051, 0o20100002150], [0, 0,
    1, 1]⟩,
   ⟨5, 0o311100030413000140210001120100013110, 0, 1, 4, 4, [0o21100003051, 0o20100002150], [0, 0,
    1, 1]⟩,
   ⟨5, 0o312100030424000140110002210200014120, 0, 1, 1, 4, [0o30300025431, 0o40300405231,
    0o20300005230, 0o21300005230], [0, 1, 2, 3]⟩,
   ⟨5, 0o214100020221000120410004240400011140, 0, 1, 4, 2, [0o50500542013, 0o60100014253,
    0o20100004350, 0o20100003250], [0, 1, 2, 3, 2]⟩,
   ⟨5, 0o213100020424000140110003210200014120, 0, 1, 1, 4, [0o70200031524, 0o100300025134,
    0o20300005230, 0o21300005230], [0, 1, 2, 3]⟩,
   ⟨5, 0o214100020321000130310004230400011140, 0, 1, 4, 2, [0o110300125430, 0o120400053412,
    0o20100004350], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (1, 0), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (0, 4)])
    (imports :=
      [(6, 0o214110020411100140422004140220011220100112210),
       (6, 0o241420020112100410221001120410042240200211120), (4, 0o241000020410000440400001140),
       (6, 0o111420010214100120124001110320044230200214220),
       (6, 0o121320010114200210224001120410034240200224120),
       (6, 0o224230020114200210142004110410024440200322120),
       (6, 0o411410040442200140122001410220042220400122240),
       (6, 0o421110040224200220413001240210014120100123110),
       (6, 0o112410010214100120423002140230044220200113320),
       (6, 0o324240030213100220234004120210023320100414110),
       (5, 0o422300040223000220410002240300033130)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1846
