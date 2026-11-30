/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1864.Base
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part7

/-!
# The refutation of $1864_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1864

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o411310040213100120124001110430033240100114310, 0, 1, 1, 1, [0o00300006532,
    0o10300006420, 0o12100003265, 0o11100003265, 0o10300006520, 0o20200315620, 0o30400563120,
    0o10300006041, 0o40200503621], [0, 1, 2, 3, 1, 1, 4, 5, 6, 7, 8, 7]⟩,
   ⟨6, 0o141310010311400430243001120420031440100143210, 0, 1, 1, 1, [0o00300006542,
    0o11300006140, 0o10300006051, 0o23400265140], [0, 1, 2, 1, 1, 2, 1, 1, 1, 2, 3]⟩,
   ⟨6, 0o141310010114300410232001120240034320100132410, 0, 1, 1, 1, [0o00300006542,
    0o12300006432, 0o10300006051, 0o12100004265, 0o11100004265, 0o40200502641, 0o20200215640], [0,
    1, 2, 3, 4, 5, 2, 6, 2]⟩,
   ⟨6, 0o411310040233100120123001310420033240100113210, 0, 1, 1, 1, [0o00300006532,
    0o10300006041, 0o12100003265, 0o11100003265, 0o10300006051, 0o43400265031, 0o34100031265,
    0o25200215630, 0o54100130562], [0, 1, 2, 3, 1, 1, 4, 5, 5, 6, 7, 4, 8, 8]⟩,
   ⟨6, 0o311410030243100120124001410320043230100114210, 0, 1, 1, 1, [0o00300006532,
    0o10300006041, 0o10100005263, 0o43200502631, 0o11300006530, 0o23200215630, 0o11300006051,
    0o52100130562], [0, 1, 1, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (3, 0), (2, 4), (2, 5), (0, 9), (0, 6)])
    (imports :=
      [(4, 0o111000010110000110100001110), (4, 0o111000010110000110300001130),
       (6, 0o213140020314100130211003120110014110300411130),
       (6, 0o413110040311100130214003120410011140300114130),
       (6, 0o114130010413100140112004110210013120400312140),
       (6, 0o314120030412100140113004110310012130400213140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1864
