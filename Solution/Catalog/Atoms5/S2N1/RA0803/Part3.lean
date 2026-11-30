/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0803.Base
public import Solution.Catalog.Atoms5.S2N1.RA0803.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0803.Part2

/-!
# The refutation of $803_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA803

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o231400020133000410320001440300034240, 0, 1, 2, 4, [0o00100124053, 0o10400154032], [0,
    1]⟩,
   ⟨5, 0o431400030321000440420001230300031240, 0, 1, 2, 3, [0o00200401523, 0o20200401523,
    0o33000043125], [0, 1, 2]⟩,
   ⟨5, 0o431400030321000440420001230400031230, 0, 1, 2, 3, [0o40200401523, 0o50200401523,
    0o33000043125], [0, 1, 2]⟩,
   ⟨5, 0o133400010432000430210004420400032130, 0, 1, 4, 1, [0o60100324150, 0o70100324150,
    0o100100324150, 0o30100004351], [0, 1, 2, 3]⟩,
   ⟨5, 0o133400010332000440210004420400032130, 0, 1, 4, 1, [0o110400250314, 0o120200402513,
    0o130300405132, 0o140400351204, 0o30100004351], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (1, 0), (1, 2), (0, 0), (1, 4), (1, 3), (1, 5), (1, 6), (1, 7), (1, 9), (1, 8),
       (1, 11), (1, 10)])
    (imports :=
      [(6, 0o413340030422100130432004230240042420400312330),
       (6, 0o313440040324200140423004230420033230100324210),
       (6, 0o414340030422100130432003230240042420400312330),
       (5, 0o324300040143000210430003330100044410),
       (6, 0o413340030322100140432004230240042420400312330),
       (6, 0o414340030322100140432003230240042420400312330),
       (6, 0o413320030423100130324004240140044210300213340),
       (6, 0o413420030423100130324004240140034210300213340),
       (6, 0o413420030424100130324004240140033210300213340),
       (6, 0o314240040341200140233003320310021440400324130),
       (6, 0o432310030143200410424002330140044210400123330),
       (6, 0o443130030432100330143004410420012330300414240),
       (6, 0o433210030133200410244004420140024310300123340)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA803
