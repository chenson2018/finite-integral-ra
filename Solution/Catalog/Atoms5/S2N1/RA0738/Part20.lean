/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part12
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part17
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part19

/-!
# The refutation of $738_{1316}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨6, 0o441320030324100340443001230440043330100214310, 0, 1, 2, 4, [0o00300006315,
    0o00300006032], [0, 1]⟩,
   ⟨6, 0o434330030134400410432003430410043430400432130, 0, 1, 4, 4, [0o00300006215,
    0o00100003061], [0, 0, 1, 1]⟩,
   ⟨6, 0o331310040444100430244001320440043330400113330, 0, 1, 4, 4, [0o00000003206,
    0o10300006452, 0o00100003264], [0, 1, 0, 0, 2, 2]⟩,
   ⟨6, 0o432410030334400440444002430440033330100133310, 0, 1, 2, 4, [0o20300046531,
    0o30300426510, 0o40300426510], [0, 1, 0, 2]⟩,
   ⟨6, 0o444440030244100320443003330440033330100314310, 0, 1, 2, 4, [0o20300026451,
    0o00300006032], [0, 1]⟩,
   ⟨6, 0o331330040313200440244001120440044330400423330, 0, 1, 4, 4, [0o00000003206,
    0o10100004065, 0o50100420365], [0, 0, 1, 0, 0, 2]⟩,
   ⟨6, 0o332240040424100430244002220440023330400313330, 0, 1, 4, 4, [0o00000003206], [0, 0, 0,
    0]⟩,
   ⟨6, 0o333240040424100430244004220440023330400313330, 0, 1, 4, 4, [0o00000003206], [0, 0, 0,
    0]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (3, 0), (4, 2), (0, 22), (1, 7), (2, 2)])
    (imports :=
      [(4, 0o243000020430000330400004430), (4, 0o244000020440000330100003310),
       (6, 0o321310040233400220334001440340044440400133330),
       (6, 0o323440040424400230242004220410033330100332110),
       (6, 0o343440040424400330342004240410033330100332110),
       (6, 0o123140010424100230344004240440013330100313310)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
