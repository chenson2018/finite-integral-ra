/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part22
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part27
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part40
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part44
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part45
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part46
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part47

/-!
# The refutation of $758_{1316}$, part 48
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 48. -/
def lemmas48 : List CycleCode.ChunkLemma :=
  [⟨6, 0o111320010434300130434001430120043410400243230, 0, 1, 2, 2, [0o01300436025,
    0o11400065324, 0o20400560243, 0o00300346025, 0o30400065243, 0o40400062435], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨6, 0o341330040321200340134001210410041430400423130, 0, 1, 2, 2, [0o50500652413,
    0o61400465032, 0o41400065032], [0, 1, 2]⟩,
   ⟨6, 0o111310010342100140314001340310042140400113130, 0, 1, 2, 2, [0o70300056432,
    0o100400063425, 0o110300056432, 0o120100043265], [0, 1, 2, 3]⟩,
   ⟨6, 0o332110040224300420412002230430013130400142430, 0, 1, 3, 2, [0o130401062435,
    0o140401062453, 0o151100014560], [0, 1, 2]⟩,
   ⟨6, 0o413430030242400120432004330120032410400432230, 0, 1, 1, 1, [0o160200120653,
    0o171200002651, 0o201200210654, 0o41000025016, 0o211200051640, 0o221000230156, 0o210200001645,
    0o150200005631, 0o150400063152, 0o230400063152, 0o241000052136, 0o251000230156], [0, 1, 2, 1,
    3, 1, 4, 5, 1, 3, 1, 6, 7, 1, 4, 8, 9, 10, 6, 7, 11]⟩,
   ⟨6, 0o421310030231400220234001420340041440300133340, 0, 1, 4, 2, [0o150400064510,
    0o260200010652, 0o270300026541, 0o300300026105], [0, 1, 2, 3, 3, 0, 2, 3]⟩,
   ⟨6, 0o144340010423100330214003220340044140300313340, 0, 1, 4, 2, [0o270300056431,
    0o260200010645, 0o300300056104, 0o150400063410], [0, 1, 2, 1, 2, 3, 3, 0, 1, 2]⟩,
   ⟨6, 0o441310030231400320234001420340041440300133340, 0, 1, 4, 2, [0o150400064510,
    0o260200010652, 0o270300026541, 0o151300026530, 0o210300026510, 0o300300026105], [0, 1, 0, 2,
    3, 4, 3, 0, 2, 5]⟩]

/-- The networks of the lemmas of part 48 are well formed and occur in no representation. -/
theorem dead48 : ∀ p ∈ lemmas48.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 2), (16, 1), (1, 45), (16, 0), (13, 0), (14, 0), (4, 4), (15, 2), (13, 1), (15, 3),
       (13, 2), (17, 0), (8, 6), (6, 1), (15, 5), (6, 0), (11, 14), (7, 0), (0, 38), (5, 8),
       (2, 20), (3, 20), (9, 1), (15, 6), (10, 0)])
    (imports :=
      [(6, 0o314410040133100110231003420220034420100111210),
       (5, 0o313100040111000110340004140300011340),
       (6, 0o321110040241200220243001320430011330400124430),
       (5, 0o431100030111000410430001130400011430), (5, 0o321400040431000230410001430100031110),
       (7, 0o241233020133210310133401410241024420130424310404131430),
       (6, 0o332420040221400420431002230410031430100231110),
       (6, 0o121310010211100220434001130340041440300113340),
       (5, 0o344400040431000330410003430100031110),
       (6, 0o121310010211100220334001140340041440300113340),
       (5, 0o344100040341000340310003340400011130),
       (7, 0o423311030344210240132204310232043420240122420401122330),
       (7, 0o423311030344120240134204310223043420420113230301224240),
       (5, 0o412300030314000140310002140300043140),
       (6, 0o141340010234300320142001410420043330100342210),
       (5, 0o213400020431000130410004430300031140),
       (6, 0o124340010314200240134003110340043440300323340),
       (5, 0o313400040123000110310004240300034140),
       (6, 0o421340030241400220431001330410041430400331130),
       (6, 0o123420010414300230314004140310033140300243140),
       (6, 0o324210040431300230143003410310021340400144130),
       (6, 0o421330030241300220431001330410041430300441140),
       (5, 0o324400040413000230410003130100034110),
       (6, 0o341340040314300340242001120430043330100342410),
       (5, 0o334100040234000420340003440100013310)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
