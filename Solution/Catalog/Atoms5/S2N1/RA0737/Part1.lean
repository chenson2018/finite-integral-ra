/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0737.Base
public import Solution.Catalog.Atoms5.S2N1.RA0737.Part0

/-!
# The refutation of $737_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA737

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o324100040431000230410003430200011120, 0, 1, 1, 2, [0o00100143250], [0]⟩,
   ⟨5, 0o423100030341000240310004340200011120, 0, 1, 1, 2, [0o10300145230], [0]⟩,
   ⟨5, 0o421100030321000240110001210300011140, 0, 1, 1, 3, [0o20300145230], [0]⟩,
   ⟨5, 0o111100010224000120320001240400013230, 0, 1, 4, 4, [0o30100321054, 0o40100321054,
    0o50100213054, 0o60100213054, 0o70100301254, 0o100100301254], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (0, 6), (0, 9), (0, 7), (0, 10)])
    (imports :=
      [(6, 0o343220040324100340431004230410023430100211110),
       (6, 0o424320030324100240431003230410043430100211110),
       (6, 0o141230010324100340431001230410023430100411110),
       (6, 0o224110020321100240431003230410011430200111120),
       (6, 0o224110020321100240431003230410011430400111130),
       (6, 0o322110040243100220431002330410014430200111120),
       (6, 0o322110040243100220431002330410014430400111130),
       (6, 0o422110030324100240431002230410013430200111120),
       (6, 0o422110030324100240431002230410013430400111130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA737
