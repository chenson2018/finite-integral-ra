/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0434.Base
public import Solution.Catalog.Atoms5.S2N1.RA0434.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0434.Part3

/-!
# The refutation of $434_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA434

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨6, 0o333310040413100430131004110310044440100111110, 0, 1, 1, 4, [0o00401560234], [0]⟩,
   ⟨6, 0o313330040144400110222004320110043210400432130, 0, 1, 1, 2, [0o10204521603,
    0o20203521604, 0o30000123056, 0o40305406132, 0o50204301625, 0o60100123064], [0, 1, 2, 2, 3, 4,
    5, 5]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 2), (1, 4), (0, 2), (1, 3), (1, 1), (0, 3)])
    (imports :=
      [(7, 0o431444030313330440144401110111034310110343110303431140),
       (7, 0o444241030333310340131203410242024420120341310201122220),
       (7, 0o122221010333330240131302410243024420130241310301444440),
       (6, 0o124420010214300220213003120410033130300244140),
       (7, 0o332313040444140430132102310223043420210112220204314120),
       (7, 0o144444010222210320311403240214032120340321140403133330),
       (6, 0o124230010214300220241003120130023310300441440)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA434
