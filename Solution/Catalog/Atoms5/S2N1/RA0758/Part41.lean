/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part20
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part21
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part27
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part32
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part34
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part35
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part40

/-!
# The refutation of $758_{1316}$, part 41
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 41. -/
def lemmas41 : List CycleCode.ChunkLemma :=
  [⟨7, 0o321443040413320230441201130212034320210341120404222130, 0, 1, 1, 1, [0o01200010756,
    0o10100150376, 0o00200060751, 0o20400076513, 0o30000136457, 0o40200064751, 0o50100150376,
    0o60400075613, 0o70100564371, 0o40200012760, 0o61400076513, 0o61200054731, 0o100000316457,
    0o111100106375], [0, 1, 2, 3, 4, 5, 6, 2, 3, 7, 8, 9, 0, 10, 11, 11, 5, 12, 2, 13]⟩,
   ⟨7, 0o144313010212310320241403120424042330220141220104133210, 0, 1, 4, 4, [0o00200062703,
    0o00100046170, 0o121500746130, 0o60400070635, 0o60400074061, 0o41100054671, 0o111100326570,
    0o00200062704, 0o00100036570, 0o121500736540, 0o60400070641, 0o40100031570, 0o131000064327,
    0o141500754601, 0o151500704126, 0o160400072641], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11,
    11, 10, 12, 1, 13, 14, 4, 15, 4, 5]⟩,
   ⟨7, 0o121312010344320240332401340213043420410142130402234130, 0, 1, 2, 2, [0o171200614725,
    0o200500714625, 0o200200641725], [0, 1, 2]⟩,
   ⟨7, 0o213334020423340130244204220121044310210443220303321140, 0, 1, 1, 1, [0o01200015760,
    0o41200012760, 0o01200016750, 0o131000016507, 0o41200012750, 0o41200013760, 0o210000024167,
    0o220400574062, 0o00200010745, 0o00200006751, 0o230100146573, 0o130000006517], [0, 1, 0, 1, 2,
    3, 0, 1, 1, 0, 1, 4, 1, 0, 5, 6, 7, 5, 2, 3, 8, 0, 8, 9, 10, 11]⟩,
   ⟨7, 0o243324020113440310443204130243044320430234330103324410, 0, 1, 2, 2, [0o20000356247],
    [0]⟩,
   ⟨7, 0o213244020434420130422304430134023210410332430103243110, 0, 1, 2, 2, [0o20000024537,
    0o240607154603, 0o210100053674], [0, 1, 2]⟩,
   ⟨7, 0o314143040232340120233403420121012410210344220304331140, 0, 1, 1, 1, [0o01200014750,
    0o01200015740, 0o131000015407, 0o250000531407, 0o41200012740, 0o41200013750, 0o250000421507,
    0o260500725401, 0o00200004751, 0o260500734501, 0o270200301765, 0o300200621740, 0o00200005741,
    0o310200056741, 0o321100341276, 0o331400374062, 0o210100051476, 0o130000005417], [0, 0, 0, 1,
    1, 1, 1, 2, 2, 2, 3, 3, 0, 0, 0, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 5, 5, 5, 1, 1, 1, 1, 7, 7,
    8, 8, 8, 9, 9, 10, 11, 12, 13, 12, 14, 15, 16, 17, 17]⟩,
   ⟨7, 0o433122030414130430421404130212013220340211140302432340, 0, 1, 2, 4, [0o340400174235,
    0o350400074125, 0o360300067451, 0o210200004715, 0o130300057041, 0o361100015276,
    0o310200046725, 0o40200042756, 0o370304657021, 0o310000012567], [0, 0, 1, 2, 3, 4, 4, 2, 3, 4,
    4, 5, 6, 7, 8, 5, 9, 2, 9, 4, 4, 5, 6, 7, 8, 2, 9, 4, 4]⟩]

/-- The networks of the lemmas of part 41 are well formed and occur in no representation. -/
theorem dead41 : ∀ p ∈ lemmas41.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code))])
    (refs :=
      [(13, 0), (3, 13), (21, 0), (20, 1), (12, 0), (3, 29), (8, 0), (4, 1), (0, 33), (4, 3),
       (15, 3), (19, 0), (20, 12), (18, 5), (10, 6), (9, 1), (21, 4), (16, 1), (6, 17), (14, 6),
       (11, 2), (7, 4), (3, 45), (1, 29), (15, 7), (12, 1), (21, 5), (2, 19), (17, 3), (18, 16),
       (16, 0), (5, 64)])
    (imports :=
      [(5, 0o313400040123000110310004240300034140),
       (6, 0o441130030213400320214001120310014140400433130),
       (6, 0o142320010231400320341002440310041340100231110),
       (6, 0o131410010131300410233001420330031440400144430),
       (5, 0o213400020431000130410004430300031140),
       (6, 0o441130030213400320214001120310014140300433140),
       (5, 0o331400040431000430410001430100031110),
       (6, 0o441230030211400320431001130410021430100431110),
       (6, 0o113140010314100140234004120340013440300313340),
       (6, 0o341130040321200340134001210310011440400423130),
       (6, 0o333140040412300430134004110210012420300343140),
       (5, 0o334100040234000420340003440100013310),
       (6, 0o333430040211400420431004130410031430100431110),
       (6, 0o433140030412300430134004110210012420300343140),
       (6, 0o424310030243400220432003330410044430100132110),
       (6, 0o124410010224300220143003210210033320400144130),
       (6, 0o214310020213400120234003120310044440300133140),
       (5, 0o324400040413000230410003130100034110),
       (6, 0o244230020414300330214003120310023140300443140),
       (7, 0o423311030344120240134204310223043420420113230301224240),
       (7, 0o231121020323140440422301230134014210430212430301343440),
       (6, 0o332420040221400420431002230410031430100231110),
       (6, 0o321110040241200220243001320430011330400124430),
       (6, 0o124340010414300230134003110430043430300343440),
       (6, 0o144130010244100320143003310210013320400414130),
       (5, 0o412300030314000140310002140300043140),
       (6, 0o221340020443100230214001320310044140100313110),
       (6, 0o321410040413400230314001140310034140100133110),
       (7, 0o423324030314110240214104120243043120230213320103114410),
       (6, 0o234340020241200420123003310410041230300324140),
       (5, 0o134200010314000440310003140100023110),
       (7, 0o431421030432120430334101440234032420340213440301213340)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
