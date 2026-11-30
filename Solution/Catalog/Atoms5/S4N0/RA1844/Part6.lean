/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1844.Base
public import Solution.Catalog.Atoms5.S4N0.RA1844.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1844.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1844.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1844.Part5

/-!
# The refutation of $1844_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1844

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o411100040322000130110001210300012130, 0, 1, 3, 4, [0o00400050432, 0o10400150432,
    0o20300005103, 0o30100312450, 0o40300245031], [0, 1, 2, 2, 3, 4]⟩,
   ⟨5, 0o141100010311000430440001140300011430, 0, 1, 2, 3, [0o50100321054, 0o60100021354,
    0o70100230451, 0o100100210354, 0o110100240351, 0o120100412350, 0o130100210453, 0o140000103425,
    0o150100210453], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨5, 0o312200030121000110410002240300021130, 0, 1, 4, 3, [0o160100421053, 0o20300005014], [0,
    1, 1, 1]⟩,
   ⟨5, 0o314100030231000120310004330400011140, 0, 1, 4, 4, [0o170100004253, 0o200300005132,
    0o210400251340, 0o220100201453], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (3, 0), (2, 0), (3, 1), (3, 2), (3, 4), (3, 6), (3, 7), (3, 8), (3, 9), (3, 3),
       (3, 5), (0, 26), (3, 10), (3, 11), (2, 2), (2, 3), (3, 12), (3, 13)])
    (imports :=
      [(5, 0o321200030121000210410001240300021130),
       (6, 0o431210040341200330121001410410021240300121130), (4, 0o432000040320000330200002220),
       (6, 0o234120020114300310141004110210014420300231130),
       (6, 0o141310010414100440314001130230034120200114320),
       (6, 0o311110030441400140331001430210011320200141120),
       (6, 0o431210040431400340131001310210021320200141120),
       (6, 0o344140030112100410123004110410012240300413130),
       (6, 0o443140040313100430121003110410013240200411120),
       (6, 0o443140040114100410123003110410014240300413130),
       (6, 0o141110010413300440344001130110013410200134120),
       (6, 0o444430040313100430121004110210043220100311110),
       (6, 0o311430030114200110134001110420044340400324240),
       (6, 0o444430040313100430121004110410043240400311140),
       (6, 0o122130010413100240332002130410013340200312120), (4, 0o123000010320000230300003230),
       (4, 0o433000040330000330200003320), (6, 0o432110040443400340344002430310013430100144110),
       (6, 0o131420010414100340443001140430044440400213340)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1844
