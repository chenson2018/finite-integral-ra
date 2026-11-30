/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2955.Base
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part8

/-!
# The refutation of $2955_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o422100040221000220410002240100011110, 0, 1, 1, 3, [0o00300005340, 0o00300005430,
    0o00300005120], [0, 1, 2, 2, 2]⟩,
   ⟨5, 0o432100040221000320410002240100011110, 0, 1, 1, 3, [0o10100134250, 0o00300005340,
    0o00300005430, 0o00300005120], [0, 1, 2, 3, 3, 1]⟩,
   ⟨5, 0o111100010234000120430001340200014320, 0, 1, 3, 3, [0o20100321054, 0o30100321054,
    0o40100004152, 0o50100321054, 0o60100321054, 0o50100230154, 0o60100230154, 0o40100004053], [0,
    1, 2, 3, 4, 2, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 0), (2, 1), (2, 3), (0, 0), (2, 2), (2, 4)])
    (imports :=
      [(4, 0o341000030410000440100001110), (6, 0o224310020423100240321004230210033220100111110),
       (6, 0o234110020431100340231004320310011330200111120),
       (6, 0o234110020431100340231004320310011330300111130), (4, 0o141000010340000430100001410),
       (6, 0o234210020431100340231004320310021330200111120),
       (6, 0o234210020431100340231004320310021330300111130)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
