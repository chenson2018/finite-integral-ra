/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0434.Base
public import Solution.Catalog.Atoms5.S2N1.RA0434.Part2

/-!
# The refutation of $434_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA434

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨7, 0o431444030313330440144401110111034310110343110303431140, 0, 1, 1, 2, [0o00100120375,
    0o10100120374], [0, 0, 0, 0, 1, 1]⟩,
   ⟨7, 0o144444010222210320311403240214032120340321140403133330, 0, 1, 1, 1, [0o00200241730,
    0o20000235167, 0o31000245167], [0, 1, 2]⟩,
   ⟨7, 0o444241030333310340131203410242024420120341310201122220, 0, 1, 3, 1, [0o30000340157,
    0o21000320157], [0, 1, 1, 0, 0]⟩,
   ⟨7, 0o332313040444140430132102310223043420210112220204314120, 0, 1, 1, 3, [0o20000321057,
    0o31000341057], [0, 0, 1, 1]⟩,
   ⟨7, 0o122221010333330240131302410243024420130241310301444440, 0, 1, 1, 1, [0o30000346157,
    0o21000326157], [0, 1, 0]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (0, 4), (0, 2)])
    (imports :=
      [(6, 0o131240010113400410114001110310024140400333130),
       (6, 0o131230010114300410113001110410023130300444140),
       (6, 0o223310020213400220214004120310044140400133130),
       (6, 0o124420010214300220213003120410033130300244140)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA434
