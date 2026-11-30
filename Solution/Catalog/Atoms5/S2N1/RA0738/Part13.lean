/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part12

/-!
# The refutation of $738_{1316}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨5, 0o343300040133000310330004440200044420, 0, 1, 3, 4, [0o00000231045, 0o10100010452,
    0o20400051032, 0o30100031052, 0o40400051043, 0o40400051024, 0o50100032150, 0o60300015032,
    0o30100021053, 0o60300015023], [0, 1, 2, 2, 2, 3, 4, 3, 5, 6, 5, 7, 7, 8, 8, 9, 9, 9]⟩,
   ⟨5, 0o443200030243000320430004330100024410, 0, 1, 3, 4, [0o70100324150, 0o10200032501,
    0o100400053240], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 4), (1, 1), (1, 2), (0, 1), (1, 3), (1, 0), (2, 1), (0, 0)])
    (imports :=
      [(6, 0o133310010334100440243004420430043330100114410),
       (5, 0o243400020434000330440004430100033310), (5, 0o444100030244000320440003330100013310),
       (5, 0o334100040234000420340003440100013310), (5, 0o444300030244000320440003330300043340),
       (5, 0o133300010333000440320004440400044230), (5, 0o324400040434000230440003430100033310),
       (6, 0o234330020343300440332003340310044440400442130),
       (5, 0o334400040233000420330003440200034420)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
