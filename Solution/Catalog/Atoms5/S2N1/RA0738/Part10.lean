/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part9

/-!
# The refutation of $738_{1316}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨6, 0o434410030324400440443003230440033330100134310, 0, 1, 2, 4, [0o00300036042], [0, 0]⟩,
   ⟨6, 0o244310020441400330244003320440041330100133310, 0, 1, 3, 3, [0o10300436201,
    0o00100013265, 0o20400361520, 0o30000043206, 0o00400063254], [0, 0, 1, 2, 3, 4]⟩,
   ⟨6, 0o333110040324100440443004230440013330100114310, 0, 1, 2, 4, [0o40400064521,
    0o50300516234, 0o30000034216], [0, 1, 2, 2, 2]⟩,
   ⟨6, 0o333110040324400440434004230440013430100133310, 0, 1, 3, 2, [0o00300036142], [0, 0, 0]⟩,
   ⟨6, 0o333410040321400440434004230440031430100133310, 0, 1, 3, 2, [0o40400064520,
    0o30000034206], [0, 1, 1]⟩,
   ⟨6, 0o333410040324400440434004230440033430100133310, 0, 1, 3, 2, [0o00300036142], [0, 0]⟩,
   ⟨6, 0o332410040321400440434002230440031430100133310, 0, 1, 3, 2, [0o60200432605,
    0o30000034206, 0o00300036152], [0, 1, 2]⟩,
   ⟨6, 0o343440040424400330342004240410033330100332110, 0, 1, 4, 4, [0o30400064213], [0, 0]⟩,
   ⟨6, 0o244140020443100330241003320410014330100311110, 0, 1, 2, 4, [0o70500634210,
    0o100500634210, 0o110500634210, 0o70500624310, 0o120100532461, 0o130500634210, 0o100500624310,
    0o110500624310, 0o140100003261], [0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 8,
    8]⟩,
   ⟨6, 0o434310030324100440443003230440043330100114310, 0, 1, 2, 4, [0o30000034216], [0, 0, 0]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (4, 10), (4, 14), (5, 1), (5, 2), (1, 10), (0, 22), (0, 24), (0, 25), (0, 26),
       (2, 3), (3, 9), (5, 3)])
    (imports :=
      [(5, 0o334400040233000420330003440200034420),
       (6, 0o424410030324400240443003230440033330100134310),
       (6, 0o343240040344400340431004330410023430400331130),
       (5, 0o444300030244000320440003330300043340), (5, 0o412400030424000130310002240400033130),
       (6, 0o133330010333300440224004420320044240400443230),
       (6, 0o323440040424400230242004220410033330100332110),
       (6, 0o432420030324100440431002230410033430100211110),
       (6, 0o312420040324100140431002230410033430100211110),
       (6, 0o332420040324100440431002230410033430100211110),
       (6, 0o442210030233400320334002440330024440400133430),
       (6, 0o434420030324100440431003230410033430100211110),
       (5, 0o112100010244000120440002330400013330)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
