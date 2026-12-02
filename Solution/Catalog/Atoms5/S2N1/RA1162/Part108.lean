/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part81
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part82
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part86
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part88
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part91
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part94
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part96
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part102
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part103
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part107

/-!
# The refutation of $1162_{1316}$, part 108
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 108. -/
def lemmas108 : List CycleCode.ChunkLemma :=
  [⟨7, 0o222242020434320230312402440213023120310342140102234110, 0, 1, 2, 2, [0o00300007632,
    0o10100003276, 0o20300007650, 0o20300007560, 0o30305347026, 0o00300007650, 0o10100005076,
    0o10300007603, 0o41006204537, 0o50102543076], [0, 1, 2, 0, 1, 3, 3, 4, 5, 6, 7, 8, 3, 9, 2, 5,
    6]⟩,
   ⟨7, 0o232442020222230420324202240131032210140323410202421320, 0, 1, 2, 2, [0o20300007452,
    0o00300007653, 0o60500721304, 0o20100003076, 0o00300007542, 0o10300007420, 0o10300007061,
    0o70104513672, 0o20100002175, 0o20300007653, 0o10300007513, 0o100005614237, 0o110005612437,
    0o10300007041, 0o10300007105], [0, 1, 0, 2, 3, 2, 3, 4, 1, 5, 3, 0, 0, 0, 6, 7, 8, 8, 8, 9,
    10, 11, 12, 9, 13, 14, 14]⟩,
   ⟨7, 0o422223030124240210432102230242023420140222310204312320, 0, 1, 2, 2, [0o00300007641,
    0o20100004071, 0o20300007362, 0o120400174065, 0o20100002176, 0o10300007150, 0o50504756031,
    0o10300007031], [0, 1, 2, 1, 0, 1, 1, 3, 4, 5, 4, 1, 6, 1, 1, 7, 7, 7, 7, 7]⟩,
   ⟨6, 0o212230020312400140431002130310022440100431110, 0, 1, 2, 2, [0o00300006541,
    0o10000004156, 0o20300006451, 0o130501645230, 0o10100005164], [0, 1, 2, 0, 2, 3, 4]⟩,
   ⟨6, 0o222210020312300240113002110430022130400144430, 0, 1, 2, 2, [0o20300006451,
    0o140304136025, 0o10000005146, 0o151104135260, 0o00300006541, 0o10100004165, 0o10000004156,
    0o20100003165, 0o160505613240, 0o170606513204], [0, 1, 2, 3, 4, 5, 6, 7, 8, 2, 9]⟩]

/-- The networks of the lemmas of part 108 are well formed and occur in no representation. -/
theorem dead108 : ∀ p ∈ lemmas108.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas81.map (fun l => (l.n, l.code)),
       lemmas82.map (fun l => (l.n, l.code)),
       lemmas86.map (fun l => (l.n, l.code)),
       lemmas88.map (fun l => (l.n, l.code)),
       lemmas91.map (fun l => (l.n, l.code)),
       lemmas94.map (fun l => (l.n, l.code)),
       lemmas96.map (fun l => (l.n, l.code)),
       lemmas102.map (fun l => (l.n, l.code)),
       lemmas103.map (fun l => (l.n, l.code)),
       lemmas107.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (2, 0), (1, 1), (9, 3), (3, 12), (11, 0), (8, 0), (7, 7), (11, 1), (10, 1),
       (10, 0), (11, 4), (11, 7), (6, 23), (4, 37), (5, 25)])
    (imports :=
      [(4, 0o222000020220000220200002220), (4, 0o222000020220000220400002230),
       (4, 0o122000010220000220200002220),
       (7, 0o341242040423220330141201210234024320120321410202223220),
       (7, 0o222224020114230210423202130441023230430224330203421420),
       (7, 0o312142040432120130342202440322012340220312220402222230),
       (6, 0o222210020114200210423002130140023210200124320),
       (7, 0o243432020222120320432104230241032420340412340202211320),
       (7, 0o222224020434210230314202440231023120130223410203121420),
       (7, 0o222224020443230230134202310213024420310223140203424120),
       (6, 0o222220020321100240121002210430021230400211430),
       (7, 0o222441020413320230213402120213034120310344140101234110),
       (7, 0o231312020124320410431201230214043420410141130202223120),
       (7, 0o242134020124230310213402220241013120140424310203431320),
       (7, 0o322221040222320220132402210143022410130242310301234440),
       (7, 0o423223030222120220134204210134022410310213440404223130)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead81 <|
      CycleCode.dead_cons dead82 <|
      CycleCode.dead_cons dead86 <|
      CycleCode.dead_cons dead88 <|
      CycleCode.dead_cons dead91 <|
      CycleCode.dead_cons dead94 <|
      CycleCode.dead_cons dead96 <|
      CycleCode.dead_cons dead102 <|
      CycleCode.dead_cons dead103 <|
      CycleCode.dead_cons dead107 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
