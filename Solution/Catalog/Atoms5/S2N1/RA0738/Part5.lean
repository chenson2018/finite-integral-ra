/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part4

/-!
# The refutation of $738_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o332410040343200440441002330410034330100121110, 0, 1, 4, 4, [0o00500654213], [0]⟩,
   ⟨6, 0o332410040343200440441002330410034330400121130, 0, 1, 4, 4, [0o00500654213], [0]⟩,
   ⟨6, 0o333420040243400420434004330440034430100233310, 0, 1, 3, 2, [0o10500620543], [0]⟩,
   ⟨6, 0o331220040234400420344001440430023330300233440, 0, 1, 2, 4, [0o20200503612,
    0o10400261543], [0, 1]⟩,
   ⟨6, 0o432430030434300430443002430430033330400444430, 0, 1, 1, 4, [0o30100543261], [0]⟩,
   ⟨6, 0o432340030433400430434002430340044440100333310, 0, 1, 3, 1, [0o30100543260], [0]⟩,
   ⟨6, 0o323410040444300230343004340340033340100144310, 0, 1, 2, 4, [0o00500652314], [0]⟩,
   ⟨6, 0o333340040324400440434004230440043430100333310, 0, 1, 3, 2, [0o30400463250], [0]⟩,
   ⟨6, 0o133230010424100430244004220440023330100413310, 0, 1, 4, 4, [0o40300436210,
    0o50500601532, 0o60500605132], [0, 0, 1, 2]⟩,
   ⟨6, 0o434420030324100440431003230410033430100211110, 0, 1, 4, 4, [0o00000543216], [0]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (1, 3), (2, 2), (0, 10), (2, 3), (2, 4)])
    (imports :=
      [(6, 0o434440030324300440433003230430033430300344440),
       (6, 0o341440040443300330233001320330034440200344420),
       (6, 0o231210020324400440443001230440023330300134340),
       (6, 0o432440030434400430444002430440033330400333330),
       (6, 0o422410030324400240443002230440033330100134310),
       (6, 0o341440040143300310233001320330034440200344420),
       (6, 0o344440040413300330233003120330034440200344420)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
