/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part22

/-!
# The refutation of $758_{1316}$, part 23
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 23. -/
def lemmas23 : List CycleCode.ChunkLemma :=
  [⟨5, 0o213400020431000130410004430300031140, 0, 1, 2, 2, [0o01500510324, 0o10300345012], [0,
    1]⟩,
   ⟨5, 0o412300030314000140310002140300043140, 0, 1, 2, 2, [0o21300205134, 0o31100240153], [0,
    1]⟩]

/-- The networks of the lemmas of part 23 are well formed and occur in no representation. -/
theorem dead23 : ∀ p ∈ lemmas23.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas18.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 3), (0, 3)])
    (imports :=
      [(6, 0o223410020434300230114004410320033140100143210),
       (6, 0o231340020243100420223001320410044230300314140),
       (6, 0o144310010234300320241003420120043310400141230),
       (6, 0o114430010424300130324003240210033220400443130)])
    (CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
