/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part39
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part41
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part58
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part63
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part74
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part76
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part77
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part78
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part79
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part81
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part82
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part83

/-!
# The refutation of $1173_{1316}$, part 84
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 84. -/
def lemmas84 : List CycleCode.ChunkLemma :=
  [⟨5, 0o112200010431000130410002430400021130, 0, 1, 1, 2, [0o00200341520, 0o10200341520,
    0o20500532014, 0o30100024153], [0, 1, 2, 3]⟩,
   ⟨5, 0o114200010431000130410003430400021130, 0, 1, 1, 2, [0o40200124530, 0o50400053214,
    0o60200413520, 0o70100024153], [0, 1, 2, 3]⟩,
   ⟨5, 0o314400040131000110320003440100031210, 0, 1, 4, 2, [0o100200140532, 0o110200003541,
    0o120200013504, 0o130200120543, 0o140300405213, 0o150200042513], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o123100010434000230210004420300013140, 0, 1, 3, 2, [0o160300005320, 0o171500504231,
    0o150200004513, 0o71100034150, 0o200300315240, 0o211500504231], [0, 0, 1, 2, 3, 4, 5, 2]⟩,
   ⟨5, 0o314400040223000120420003230400034230, 0, 1, 2, 2, [0o220300135204, 0o230100312054], [0,
    1]⟩,
   ⟨5, 0o222400020431000230410002430100031110, 0, 1, 1, 2, [0o240200043521, 0o250200043521], [0,
    1]⟩,
   ⟨5, 0o113100010213000120320004140300014240, 0, 1, 2, 1, [0o261200203514, 0o160300005142,
    0o270500543210, 0o300500532014, 0o310300325014, 0o320000410325, 0o330300145203,
    0o340300415203], [0, 1, 2, 3, 1, 4, 5, 6, 7]⟩,
   ⟨5, 0o311400040133000110420001430400034230, 0, 1, 4, 4, [0o350300025413, 0o360000004105,
    0o370300045213, 0o400300135204, 0o411300025431, 0o420300025431, 0o430100103254,
    0o441300345201, 0o451300025413, 0o461100340251, 0o470400051403, 0o501100430251], [0, 1, 2, 1,
    3, 4, 5, 1, 6, 7, 8, 1, 9, 10, 1, 11]⟩]

/-- The networks of the lemmas of part 84 are well formed and occur in no representation. -/
theorem dead84 : ∀ p ∈ lemmas84.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas58.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code)),
       lemmas74.map (fun l => (l.n, l.code)),
       lemmas76.map (fun l => (l.n, l.code)),
       lemmas77.map (fun l => (l.n, l.code)),
       lemmas78.map (fun l => (l.n, l.code)),
       lemmas79.map (fun l => (l.n, l.code)),
       lemmas81.map (fun l => (l.n, l.code)),
       lemmas82.map (fun l => (l.n, l.code)),
       lemmas83.map (fun l => (l.n, l.code))])
    (refs :=
      [(18, 1), (18, 0), (8, 27), (6, 17), (18, 2), (18, 3), (16, 30), (16, 17), (18, 4), (11, 5),
       (16, 16), (18, 5), (15, 35), (2, 0), (14, 1), (1, 21), (18, 6), (0, 43), (18, 7), (17, 32),
       (15, 28), (18, 8), (10, 21), (16, 11), (17, 33), (16, 31), (13, 6), (18, 9), (18, 10),
       (18, 11), (4, 0), (17, 34), (14, 36), (5, 3), (12, 17), (9, 15), (7, 25), (12, 6), (3, 7),
       (5, 19), (1, 38)])
    (imports :=
      [(6, 0o132410010231200420234002420210031420100123110),
       (6, 0o132410010241200420234002320210031420100123110),
       (6, 0o341240040413100330141001110320024340200311220),
       (6, 0o123110010143300210241004320240014320300141340),
       (6, 0o332440040123100410112002210210034120100312110),
       (6, 0o111320010222400120431001230410042430300231140),
       (6, 0o411120030423400130441001230410014330100231110),
       (5, 0o143300010431000330240004420300041340),
       (6, 0o312440040423100130412002230210034120100312110),
       (5, 0o143100010443000330420004330400014230), (5, 0o421300030114000210310001140300043140),
       (6, 0o412340030221100120431002230410041430300311140),
       (6, 0o411430030421100130223001220310031240400414130),
       (5, 0o134300010231000420230003420400041430), (4, 0o144000010440000330100003310),
       (6, 0o313420040114300110214004120420033130400243230),
       (6, 0o314140040224300120324003240210013220100343110),
       (6, 0o314420040114300110214003120420033130400243230),
       (6, 0o223430020423400230421004230210034220300431140),
       (6, 0o223440020342300240231004320230032420400341430),
       (6, 0o311110040232200120243001420220012320400124230),
       (6, 0o311110040242200120243001320220012320400124230),
       (6, 0o224410020323100240211003220110034110300111140),
       (6, 0o324120040113100210213003120320014140300214240),
       (6, 0o342110040231100320231002420410011430400111130),
       (6, 0o243110020323100340213004220410014130400114130),
       (6, 0o311110040314100140422001130220013220400112230),
       (6, 0o414310030311100140322003140220041220400112230),
       (6, 0o341110040143100310322001340220014220400112230),
       (6, 0o243340020114100310244004120130043310400313430), (4, 0o143000010430000330400004430),
       (6, 0o342340040411300330144002110410041330400343130),
       (6, 0o433410030413400430133004110210034420300134140),
       (6, 0o234340020411300430113003110410041130400344130),
       (6, 0o243430020311400340214004120310031140300433140),
       (6, 0o443310030424300330114004210310043140300143140),
       (6, 0o341440040113100310343001140230034320400314430),
       (6, 0o234430020413100430233003120140034410300414340),
       (6, 0o341440040313100340234001120430034430300313440),
       (5, 0o413300030144000110430004330400043430),
       (6, 0o431310030413400430234001120430044430300133440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead58 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead74 <|
      CycleCode.dead_cons dead76 <|
      CycleCode.dead_cons dead77 <|
      CycleCode.dead_cons dead78 <|
      CycleCode.dead_cons dead79 <|
      CycleCode.dead_cons dead81 <|
      CycleCode.dead_cons dead82 <|
      CycleCode.dead_cons dead83 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
