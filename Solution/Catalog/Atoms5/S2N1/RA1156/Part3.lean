/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1156.Base
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part2

/-!
# The refutation of $1156_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1156

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o214300020422000130220003220300042240, 0, 1, 1, 2, [0o00500510324, 0o10000132405,
    0o20100103254, 0o30200130524, 0o40100310254, 0o50400150324, 0o60500513042, 0o70100134250], [0,
    1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨5, 0o412200030422000130220002220400022230, 0, 1, 1, 2, [0o100500513042, 0o110300315042,
    0o120300315042, 0o130500513042], [0, 1, 2, 3]⟩,
   ⟨5, 0o213300020322000140320004240300042240, 0, 1, 1, 2, [0o141400051324, 0o150500503124,
    0o160200301542, 0o170500501342, 0o200500503412, 0o210200301542], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 2), (0, 1), (2, 1), (0, 3), (0, 0), (2, 2), (2, 3), (2, 4), (0, 7), (0, 6),
       (2, 5), (1, 0), (2, 7), (2, 9), (0, 10), (2, 6), (2, 8)])
    (imports :=
      [(6, 0o214410020322300140224003220420032230100143210),
       (6, 0o223320020422300230123004210320042240100244210),
       (6, 0o322230040221400220442002230310021340100432110),
       (6, 0o232230020244200420124002310420023230100423210),
       (6, 0o224420020322300240214003220310032140400243130),
       (6, 0o232230020133100410224002420420024230100413210),
       (6, 0o231230020233200420224001420420024230100423210),
       (6, 0o232230020244200420133002310420023430100424210),
       (6, 0o241440020242200320234001320220032420100323210),
       (6, 0o232340020242200420134002310220042420100323210),
       (6, 0o242340020242200320134002310220042420100323210),
       (6, 0o231330020242200420234001320220042420100423210),
       (5, 0o242200020233000320420002430100024210),
       (6, 0o142310010242400320232002320440042430100132310),
       (6, 0o223230020414200230244004120230023320100423410),
       (6, 0o124330010424200230244003220230043320100423410),
       (6, 0o131230010244200420223001320310023240400424130),
       (6, 0o224230020414200230244003120230023320100423410)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1156
