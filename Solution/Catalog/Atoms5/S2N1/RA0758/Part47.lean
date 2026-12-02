/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part22
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part27
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part40
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part41
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part45

/-!
# The refutation of $758_{1316}$, part 47
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 47. -/
def lemmas47 : List CycleCode.ChunkLemma :=
  [⟨7, 0o423311030344210240132204310232043420240122420401122330, 0, 1, 4, 4, [0o00000060257,
    0o11200024765, 0o10200054762, 0o20200023754, 0o21200051736, 0o00200016705, 0o30100612075,
    0o10400070631, 0o41100162075, 0o50400175026, 0o20200040725, 0o60300007631, 0o70000401367], [0,
    1, 2, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 11]⟩,
   ⟨7, 0o314221040332420140243403420234022320140234410301233340, 0, 1, 4, 2, [0o100100054076,
    0o60200056703, 0o20200050736, 0o111102310674, 0o121101604375, 0o60300007654, 0o21200034756,
    0o120101640573], [0, 1, 2, 3, 2, 4, 0, 5, 6, 7]⟩,
   ⟨7, 0o314312040231140120223403420421041230340114240302331340, 0, 1, 2, 4, [0o100100021476,
    0o60300047621, 0o131300027015], [0, 1, 2, 2, 2]⟩,
   ⟨7, 0o213134020424340130214204220221013120120443210303321240, 0, 1, 1, 1, [0o11200015760,
    0o21200013760, 0o140000204317, 0o101000036107, 0o150100201476, 0o11200016750, 0o131000016507,
    0o00000042517, 0o10200005761, 0o160200204751, 0o130000006517, 0o10200010745, 0o10200006751,
    0o170100146573], [0, 1, 2, 1, 0, 1, 3, 4, 1, 5, 6, 7, 0, 8, 9, 10, 11, 0, 8, 12, 13, 10]⟩]

/-- The networks of the lemmas of part 47 are well formed and occur in no representation. -/
theorem dead47 : ∀ p ∈ lemmas47.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 0), (5, 0), (4, 0), (12, 4), (3, 8), (2, 20), (4, 1), (0, 50), (11, 0), (10, 5),
       (10, 4), (8, 0), (1, 14), (12, 7), (9, 4), (6, 6)])
    (imports :=
      [(5, 0o134200010314000440310003140100023110), (5, 0o313400040123000110310004240300034140),
       (5, 0o213400020431000130410004430300031140),
       (6, 0o131440010243200420413001330410034130100324110),
       (6, 0o123420010414300230314004140310033140300243140),
       (6, 0o324210040431300230143003410310021340400144130),
       (5, 0o412300030314000140310002140300043140),
       (6, 0o221210020321400240413001230410021130300134140),
       (5, 0o321400040431000230410001430100031110),
       (7, 0o213244020434420130422304430134023210410332430103243110),
       (7, 0o243324020113440310443204130243044320430234330103324410),
       (5, 0o334100040234000420340003440100013310),
       (6, 0o212130020214100120242002120230013320100412410),
       (6, 0o211310020421300130314001240310041140400143130),
       (6, 0o214310020213400120234003120310044440300133140),
       (7, 0o423311030344120240134204310223043420420113230301224240)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
