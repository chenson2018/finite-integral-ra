/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1224.Base
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part7

/-!
# The refutation of $1224_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1224

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨5, 0o111300010141000110410001330400041130, 0, 1, 2, 1, [0o00000034215, 0o10500503214,
    0o10500502314], [0, 1, 2]⟩,
   ⟨5, 0o111100010134000110110001410100013110, 0, 1, 3, 2, [0o20500541230, 0o30100021453,
    0o40100041253, 0o30100041253, 0o50100034251], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o113100010141000110410004330100011110, 0, 1, 1, 1, [0o60300325014, 0o70100032054,
    0o70000032045, 0o70100042053, 0o100300125043, 0o70100043052, 0o100300135042], [0, 1, 2, 3, 4,
    5, 6]⟩,
   ⟨5, 0o412100030141000110240002320300011340, 0, 1, 1, 1, [0o110400152430, 0o120200142530], [0,
    1]⟩,
   ⟨5, 0o112100010134000110210002420200013120, 0, 1, 1, 3, [0o130000304215], [0]⟩,
   ⟨5, 0o113200010122000110220004220300022240, 0, 1, 4, 2, [0o140000143205, 0o150000421305,
    0o150000431205], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (4, 0), (4, 1), (1, 0), (3, 1), (2, 0), (4, 2), (3, 3), (4, 3), (4, 5), (4, 6),
       (4, 7), (4, 8), (4, 9)])
    (imports :=
      [(6, 0o141320010114200310114001110420043130100223210),
       (6, 0o242130020113400310141002110410014330100431110),
       (6, 0o222340020111100210141002110110041310400311130),
       (5, 0o112100010124000110410002230300013140), (5, 0o114100010124000110410003230100013110),
       (5, 0o114300010141000110410003330200041120),
       (6, 0o111410010114100110111001110110033110400111130),
       (5, 0o111100010111000110110001110400011130),
       (6, 0o311430040111100110134001110110031410100413110),
       (6, 0o122330010244100220114002310410043130100413110),
       (6, 0o221330020144100210214001320410043130100413110),
       (6, 0o411330030112100110121001110210042220400411130),
       (6, 0o422320030112100210121002110210042220400211130),
       (6, 0o131210010212100420232001120230022420400112430)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1224
