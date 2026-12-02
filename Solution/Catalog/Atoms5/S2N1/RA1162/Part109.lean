/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part72
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part81
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part94
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part98
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part102
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part103
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part105
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part108

/-!
# The refutation of $1162_{1316}$, part 109
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 109. -/
def lemmas109 : List CycleCode.ChunkLemma :=
  [⟨6, 0o242430020222200320442002230110032310400422130, 0, 1, 1, 2, [0o00300426510,
    0o10104315260, 0o20300006043, 0o30104325061, 0o40003450216, 0o50403561024, 0o60303146520], [0,
    1, 2, 2, 2, 3, 4, 5, 6]⟩,
   ⟨7, 0o242223020343240340211402320341024140310221340204331120, 0, 1, 2, 2, [0o20300007561,
    0o20300007651, 0o70300007651, 0o100101206573, 0o110300007150], [0, 1, 2, 3, 1, 4, 0]⟩,
   ⟨7, 0o222212020142430210143202310134022310310134440202423120, 0, 1, 2, 2, [0o70300007640,
    0o110300007014, 0o20300007460, 0o120006105237, 0o20100006170, 0o130500750263, 0o130500703465,
    0o100300547163], [0, 1, 1, 2, 3, 4, 3, 4, 5, 0, 1, 4, 6, 4, 7]⟩]

/-- The networks of the lemmas of part 109 are well formed and occur in no representation. -/
theorem dead109 : ∀ p ∈ lemmas109.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas72.map (fun l => (l.n, l.code)),
       lemmas81.map (fun l => (l.n, l.code)),
       lemmas94.map (fun l => (l.n, l.code)),
       lemmas98.map (fun l => (l.n, l.code)),
       lemmas102.map (fun l => (l.n, l.code)),
       lemmas103.map (fun l => (l.n, l.code)),
       lemmas105.map (fun l => (l.n, l.code)),
       lemmas108.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 0), (9, 0), (1, 1), (8, 0), (9, 1), (6, 1), (4, 6), (0, 0), (9, 2), (3, 0), (2, 26),
       (5, 16)])
    (imports :=
      [(6, 0o222220020321100240121002210430021230400211430),
       (7, 0o222242020434320230312402440213023120310342140102234110),
       (4, 0o122000010220000220200002220),
       (7, 0o222232020432240230214102420314022140130423110202313420),
       (7, 0o232442020222230420324202240131032210140323410202421320),
       (7, 0o334242040143220410213203320412024130120324110202222220),
       (7, 0o423342030223140220222204220431044230230312420102321410),
       (4, 0o222000020220000220200002220),
       (7, 0o422223030124240210432102230242023420140222310204312320),
       (4, 0o222000020220000220400002230),
       (7, 0o122223010234420220413202430241023120140234310104221310),
       (6, 0o223410020322400240123004210210032220200134120)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead72 <|
      CycleCode.dead_cons dead81 <|
      CycleCode.dead_cons dead94 <|
      CycleCode.dead_cons dead98 <|
      CycleCode.dead_cons dead102 <|
      CycleCode.dead_cons dead103 <|
      CycleCode.dead_cons dead105 <|
      CycleCode.dead_cons dead108 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
