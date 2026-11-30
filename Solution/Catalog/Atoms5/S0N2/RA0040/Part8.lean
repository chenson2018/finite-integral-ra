/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part0
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part1
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part3
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part4
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part5
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part6
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part7

/-!
# The refutation of $40_{83}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o214430010123200220213003110320034240300414140, 0, 1, 2, 2, [0o00200002631], [0]⟩,
   ⟨6, 0o131220020123200420213002110320014240300114140, 0, 1, 2, 2, [0o00200002631], [0, 0, 0]⟩,
   ⟨6, 0o131220020223200410213002110320014240300114140, 0, 1, 2, 2, [0o00200002631,
    0o10200032614], [0, 0, 0, 1]⟩,
   ⟨6, 0o134320020314400440141003220310043340200132210, 0, 1, 1, 1, [0o20400062041,
    0o30400062140, 0o41000452036, 0o50000032456, 0o60000450236, 0o71100452063, 0o100400065140,
    0o110300006213, 0o120300426013, 0o20400060534, 0o110400065043, 0o130300426013, 0o140200431620,
    0o150200134620, 0o160300016042], [0, 0, 1, 1, 2, 3, 4, 5, 6, 1, 1, 7, 7, 7, 7, 7, 7, 7, 8, 8,
    9, 10, 11, 12, 12, 13, 13, 13, 14, 14, 14]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 0), (5, 5), (6, 4), (2, 2), (0, 13), (4, 0), (0, 22), (0, 7), (6, 3), (1, 1), (0, 21),
       (0, 20), (3, 11), (3, 10), (2, 1)])
    (imports :=
      [(5, 0o124400020213000110320003240100034120),
       (6, 0o412410030211100210431001230210032410400222230),
       (5, 0o222100010123000120310001140400024230), (5, 0o213200010321000240320004140400012130),
       (6, 0o124320020413200130212003210120044220300111140),
       (5, 0o144300020231000310210003410400042230),
       (6, 0o241330010243100310221002310210044110300422240),
       (6, 0o124330020411300130221003210210042110400442230),
       (5, 0o314200040312000240320003240400011130), (5, 0o121200020213000110320002240300014140),
       (6, 0o114430020413200230212003210120034220300411140),
       (6, 0o124430020413200130212003210120034220300411140),
       (6, 0o341140040431100330242002410320022340100321120),
       (6, 0o332420040431100430214001410320032240100123120),
       (5, 0o223400010243000110320004340100034120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
