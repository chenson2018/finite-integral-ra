/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part10

/-!
# The refutation of $738_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o324400040434000230440003430100033310, 0, 1, 3, 2, [0o00300035142], [0]⟩,
   ⟨5, 0o444100030244000320440003330100013310, 0, 1, 4, 4, [0o10300435210, 0o20300435210,
    0o30000043215], [0, 1, 2]⟩,
   ⟨5, 0o334100040234000420340003440100013310, 0, 1, 3, 2, [0o40400053420, 0o40400052430,
    0o50400153240, 0o00100043251], [0, 1, 2, 3]⟩,
   ⟨5, 0o133300010333000440320004440400044230, 0, 1, 4, 4, [0o60000421035, 0o70100421053,
    0o70100321054, 0o100100421053, 0o30000012045, 0o110100421053, 0o30000012035, 0o110100321054],
    [0, 1, 2, 3, 4, 5, 6, 4, 6, 7, 4]⟩,
   ⟨5, 0o243400020434000330440004430100033310, 0, 1, 3, 2, [0o00100024351], [0]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 10), (2, 0), (1, 1), (1, 2), (2, 1), (2, 2), (2, 4), (2, 3), (2, 5)])
    (imports :=
      [(5, 0o334400040233000420330003440200034420),
       (6, 0o424410030324400240443003230440033330100134310),
       (6, 0o434410030324400440443003230440033330100134310),
       (5, 0o444300030244000320440003330300043340), (5, 0o412400030424000130310002240400033130),
       (6, 0o244310020441400330244003320440041330100133310),
       (6, 0o333110040324100440443004230440013330100114310),
       (6, 0o333410040321400440434004230440031430100133310),
       (6, 0o333110040324400440434004230440013430100133310),
       (6, 0o333410040324400440434004230440033430100133310)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
