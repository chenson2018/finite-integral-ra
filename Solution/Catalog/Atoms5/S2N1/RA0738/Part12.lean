/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part11

/-!
# The refutation of $738_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨6, 0o133310010334100440243004420430043330100114410, 0, 1, 3, 4, [0o00400063245,
    0o10100054362, 0o20300036254, 0o30400063214, 0o40400063205, 0o50200032601], [0, 1, 2, 3, 3, 4,
    5, 5, 4, 5, 5, 4, 5]⟩,
   ⟨6, 0o234330020343300440332003340310044440400442130, 0, 1, 4, 4, [0o60000035426,
    0o70000341526, 0o70000351426, 0o00100005462, 0o20100031064, 0o30000013056, 0o30000013046,
    0o20100031065, 0o30000015426], [0, 1, 2, 3, 4, 5, 4, 6, 5, 7, 3, 8, 5, 8]⟩,
   ⟨6, 0o123140010424100230344004240440013330100313310, 0, 1, 2, 4, [0o100200243615,
    0o110300326410, 0o120200043615, 0o130300326410], [0, 1, 1, 2, 3, 3]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 1), (4, 3), (4, 0), (2, 1), (4, 2), (4, 4), (3, 8), (3, 9), (0, 18), (0, 22), (1, 12),
       (3, 7)])
    (imports :=
      [(5, 0o444100030244000320440003330100013310), (5, 0o133300010333000440320004440400044230),
       (5, 0o324400040434000230440003430100033310), (5, 0o444300030244000320440003330300043340),
       (5, 0o334100040234000420340003440100013310), (5, 0o243400020434000330440004430100033310),
       (6, 0o244140020443100330241003320410014330100311110),
       (6, 0o434310030324100440443003230440043330100114310),
       (6, 0o242440020444100330242002320410033330100312110),
       (6, 0o323440040424400230242004220410033330100332110),
       (6, 0o132130010444100430242002320410013330100412110),
       (6, 0o343440040424400330342004240410033330100332110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
