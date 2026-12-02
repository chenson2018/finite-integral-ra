/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part18

/-!
# The refutation of $1173_{1316}$, part 19
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 19. -/
def lemmas19 : List CycleCode.ChunkLemma :=
  [⟨5, 0o114300010243000120220003320400044230, 0, 1, 2, 4, [0o00300235014], [0]⟩,
   ⟨6, 0o433410030243100420343004340230034320400114430, 0, 1, 2, 2, [0o10300046125,
    0o21400260453, 0o30300436125, 0o40400561423], [0, 1, 2, 3]⟩,
   ⟨7, 0o442312030141340310144102310213041320320143140302314240, 0, 1, 2, 2, [0o50400174265,
    0o60400174265, 0o70200605714], [0, 1, 2]⟩,
   ⟨7, 0o324321040311140240214303120421041130240213220101341310, 0, 1, 2, 4, [0o101500701654,
    0o110500753162, 0o121200360725, 0o11200042705], [0, 1, 2, 3]⟩,
   ⟨7, 0o334243040411330430232103120234021420220342420304413240, 0, 1, 3, 2, [0o130200065703,
    0o140100153270, 0o70000436207], [0, 1, 2, 0, 1]⟩,
   ⟨7, 0o314234040323120140143303210243024320220414320403244230, 0, 1, 2, 4, [0o70000536217,
    0o150400473216, 0o10400076214, 0o11000043217], [0, 1, 2, 3, 3, 2, 3]⟩,
   ⟨7, 0o412321030411430130134402110234041420220233420301433240, 0, 1, 2, 3, [0o160607634125,
    0o70200204756, 0o10000043217], [0, 1, 2, 2]⟩]

/-- The networks of the lemmas of part 19 are well formed and occur in no representation. -/
theorem dead19 : ∀ p ∈ lemmas19.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code))])
    (refs :=
      [(10, 0), (3, 0), (10, 3), (1, 40), (5, 23), (6, 2), (6, 1), (10, 2), (2, 20), (9, 46),
       (10, 1), (8, 4), (0, 15), (4, 34), (7, 10)])
    (imports :=
      [(6, 0o242210020134100310243002420340023340300114340),
       (5, 0o134300010231000420230003420400041430),
       (6, 0o344330040213100320113003110420044130400414230),
       (6, 0o243430020143400310231004320230034420400431430),
       (6, 0o344330040233100320423003430420044230400414230),
       (6, 0o234140020434100430431003430410013430400311130),
       (6, 0o234140020433100430431003430410014430400311130),
       (6, 0o243140020324100340231004220240013420300311340),
       (6, 0o231340020114300410214001120420043130400343230),
       (6, 0o414120030114100110234003120220013420300213240),
       (6, 0o411310030134400110244001420230043320100133410),
       (5, 0o313400040431000130410004430300031140),
       (6, 0o442230030114300310214002120420023130400443230),
       (6, 0o214310020134400110243003420220043320400134230),
       (7, 0o112342010212340120132102110433042430230342420102314410)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
