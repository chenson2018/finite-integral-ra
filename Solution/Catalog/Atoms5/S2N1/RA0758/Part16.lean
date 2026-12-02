/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part12
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part13
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part15

/-!
# The refutation of $758_{1316}$, part 16
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 16. -/
def lemmas16 : List CycleCode.ChunkLemma :=
  [⟨6, 0o443130030212400320431004130410012430400431130, 0, 1, 2, 2, [0o00202031645,
    0o10202431605], [0, 1]⟩,
   ⟨6, 0o211430020421300130314001240310031140400443130, 0, 1, 2, 2, [0o20200103625,
    0o30003145026], [0, 1]⟩,
   ⟨6, 0o113110010411100130243004120430011330400114430, 0, 1, 2, 2, [0o40300106325,
    0o51200021635, 0o61500630214, 0o41300016234, 0o60500621305, 0o50200130624], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨6, 0o131110010134100410243001420430013330400114430, 0, 1, 2, 2, [0o60500631205], [0, 0]⟩,
   ⟨6, 0o131310010233400420314001440130044110400133430, 0, 1, 2, 2, [0o60500630425,
    0o70400360245], [0, 1]⟩,
   ⟨6, 0o331110040134100410243001420430013330400114430, 0, 1, 2, 2, [0o60500631205], [0, 0]⟩,
   ⟨6, 0o114230010413100130234003120340024440300413340, 0, 1, 2, 2, [0o60500612504], [0]⟩,
   ⟨6, 0o144230010413100330234003120340024440300413340, 0, 1, 2, 2, [0o60500612504], [0]⟩,
   ⟨6, 0o333340040412300430431004130410042430100341110, 0, 1, 2, 2, [0o100301426035,
    0o110201420653], [0, 1]⟩,
   ⟨6, 0o111440010432100130413001430410032130300314140, 0, 1, 2, 2, [0o121300016235,
    0o130300056423, 0o140300246035, 0o150300056423, 0o160300426035], [0, 1, 2, 0, 3, 4]⟩,
   ⟨6, 0o331140040414300430441001130410013330100341110, 0, 1, 2, 2, [0o171300216540,
    0o201400160542, 0o211300126540], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 16 are well formed and occur in no representation. -/
theorem dead16 : ∀ p ∈ lemmas16.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 0), (6, 1), (5, 0), (6, 2), (0, 14), (3, 7), (5, 4), (1, 5), (6, 3), (4, 2), (0, 5),
       (5, 6), (3, 18), (5, 7), (3, 19), (3, 25), (5, 11), (2, 15)])
    (imports :=
      [(7, 0o134414010132340410332303440221032420120142210303341240),
       (7, 0o134414010221430420331303240241031420240131320403441330),
       (6, 0o412430030321400140431002230410031430100431110),
       (7, 0o131434010134420410232301420312033440120432110303242240),
       (6, 0o423310030244100220212004320210043120400112130),
       (6, 0o342310040312300340241002120230042320100141410),
       (6, 0o221240020423400230341001240310024340100331110),
       (6, 0o443240030241400320431004330410021430100331110),
       (7, 0o232144020113440410413402130241014120130334310403331430),
       (7, 0o231244020133440410144301410231024320140333410303341340),
       (6, 0o321340040241400220431001330410041430100331110),
       (6, 0o321140040211100220434001130340011440300313340),
       (6, 0o441310030314100340243001120430043330100114410),
       (6, 0o321140040211100220334001140340011440300313340),
       (6, 0o341410040413100330243001120430034330100114410),
       (6, 0o321110040214100220222001120430013230400112430),
       (6, 0o211440020221400120431001230410031430100331110),
       (6, 0o421410030311100240412001130430031130400112430)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
