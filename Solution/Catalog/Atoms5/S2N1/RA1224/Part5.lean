/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1224.Base
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part4

/-!
# The refutation of $1224_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1224

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o411110030234400120411001430110013110400131130, 0, 1, 1, 4, [0o00300026543,
    0o10500632541, 0o20500632541, 0o30300426310, 0o40500632541, 0o50200243610], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨6, 0o411110030234400120411001430410013130400131130, 0, 1, 3, 1, [0o00300026543,
    0o10500632540], [0, 1]⟩,
   ⟨6, 0o111140010111300110141001110410011330200341120, 0, 1, 2, 1, [0o60400563204,
    0o70100352461, 0o100100052461, 0o100100053461], [0, 1, 2, 3]⟩,
   ⟨6, 0o241110020334400340111001410410013130400131130, 0, 1, 3, 1, [0o00300036245,
    0o20500653240, 0o40500653240], [0, 1, 2]⟩,
   ⟨6, 0o222340020111100210141002110110041310100311110, 0, 1, 3, 1, [0o110200023651,
    0o120100253160, 0o110200043651, 0o130100534261, 0o140100543261, 0o150100543261], [0, 1, 0, 2,
    3, 4, 5]⟩,
   ⟨6, 0o111230010112400110124001110410022230100433110, 0, 1, 1, 1, [0o160000254316,
    0o170100014365], [0, 1]⟩,
   ⟨6, 0o111240010112400110124001110410022230100333110, 0, 1, 1, 1, [0o160000254316], [0]⟩,
   ⟨6, 0o122340010322400240141002210110042310100331110, 0, 1, 3, 1, [0o120100253160,
    0o110200023651], [0, 1, 0]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (0, 9), (0, 3), (1, 4), (0, 4), (1, 5), (1, 6), (0, 10), (3, 2), (2, 0), (3, 5),
       (3, 6), (3, 7), (3, 8), (3, 9), (0, 1)])
    (imports :=
      [(5, 0o114300010141000110410003330200041120),
       (6, 0o113440010412100130141004110410032330400311130),
       (6, 0o131440010412100430141001110410032330400311130),
       (6, 0o332440040431100430141002410110031310400311130),
       (6, 0o331440040412100430141001110410032330400311130),
       (6, 0o434110030234400420411003430410013130400131130),
       (6, 0o311410040222300120111001210110032110400141130),
       (6, 0o111240010114100110124001110410023230100313110),
       (6, 0o314220040114100110124003110410023230100213110),
       (5, 0o112100010124000110410002230300013140),
       (6, 0o211110020234400120411001430110013110400131130),
       (6, 0o222330020111400210141002110410041330100431110),
       (6, 0o222130020114100210124002110410013230100413110),
       (6, 0o222330020114100210124002110410043230100413110),
       (6, 0o111430010112200110122001110220032220100422210),
       (6, 0o133140010221200420121004210210011220300321140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1224
