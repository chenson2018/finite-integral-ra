/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part173
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part188
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1430
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1454
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1456
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1712
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1756
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1769
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1778
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1782
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1784
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1813
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1814
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1815
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1815. -/
def lemmas1815 : List CycleCode.ChunkLemma :=
  [⟨8, 0o143343110134213410443333340134434410113423310413134140213343120, 0, 1, 2, 4,
    [0x01115763480, 0x11035476108, 0x20064531708, 0x31014536708, 0x40786534701, 0x51224730856,
    0x61473584160, 0x71051364708, 0x80235047816, 0x91570815634, 0xa0017563408, 0xb0340268713,
    0xc1272304856, 0xd1117306485, 0xe1467583140, 0xf1107536184, 0x100530847256], [0, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 10, 11, 0, 2, 4, 12, 6, 7, 8, 9, 10, 13, 14, 15, 0, 1, 2, 3, 4, 16, 9]⟩]

/-- The networks of the lemmas of part 1815 are well formed and occur in no representation. -/
theorem dead1815 : ∀ p ∈ lemmas1815.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas173.map (fun l => (l.n, l.code)),
       lemmas188.map (fun l => (l.n, l.code)),
       lemmas1430.map (fun l => (l.n, l.code)),
       lemmas1454.map (fun l => (l.n, l.code)),
       lemmas1456.map (fun l => (l.n, l.code)),
       lemmas1712.map (fun l => (l.n, l.code)),
       lemmas1756.map (fun l => (l.n, l.code)),
       lemmas1769.map (fun l => (l.n, l.code)),
       lemmas1778.map (fun l => (l.n, l.code)),
       lemmas1782.map (fun l => (l.n, l.code)),
       lemmas1784.map (fun l => (l.n, l.code)),
       lemmas1813.map (fun l => (l.n, l.code)),
       lemmas1814.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 11), (5, 12), (5, 13), (5, 14), (7, 25), (3, 7), (9, 21), (11, 0), (6, 30), (0, 23),
       (5, 19), (1, 28), (2, 11), (12, 0), (10, 0), (8, 23), (4, 7)])
    (imports :=
      [(8, 0o441133240313314430144111110342413430124334410133112210224144320),
       (8, 0o314314230331441130443314340141431410142143410234431420221142320),
       (8, 0o314113230414342140434314140133214310324134330113433210222124120),
       (8, 0o341142330314432430313411130344214130142443410142344410232122420),
       (8, 0o313112430143131110444333440133113410344114330132333410241314320),
       (8, 0o431114240413134340413311140443313140244113420144333410124134410),
       (8, 0o433441140341134330434143440131241310343414330121311410414423240),
       (8, 0o431334440113423310314441130414433140431344140114244310243441120),
       (8, 0o431331440344331330412231440314334130431332140431324340141331310),
       (8, 0o114314410224443120314424230411334140133144110344441330143233410),
       (8, 0o331142430413311340144311110433213440131434310422133340241121220),
       (8, 0o433234140132123310224413320311422230141314110334241430113141310),
       (8, 0o341433130114242410414331140324444130134324210143434310112344410),
       (8, 0o412133440411443140431132140432411340421341340233412220143341310),
       (8, 0o114314410314441130134344110132234310114144310324432130341424230),
       (8, 0o144422310341444430314134430311141130144244110332411430234314320),
       (8, 0o331314430241133320143131410334331430441113340324314430143331210)])
    (CycleCode.dead_cons dead173 <|
      CycleCode.dead_cons dead188 <|
      CycleCode.dead_cons dead1430 <|
      CycleCode.dead_cons dead1454 <|
      CycleCode.dead_cons dead1456 <|
      CycleCode.dead_cons dead1712 <|
      CycleCode.dead_cons dead1756 <|
      CycleCode.dead_cons dead1769 <|
      CycleCode.dead_cons dead1778 <|
      CycleCode.dead_cons dead1782 <|
      CycleCode.dead_cons dead1784 <|
      CycleCode.dead_cons dead1813 <|
      CycleCode.dead_cons dead1814 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
