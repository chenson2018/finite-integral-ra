/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part31
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part41

/-!
# The refutation of $584_{1316}$, part 43
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 43. -/
def lemmas43 : List CycleCode.ChunkLemma :=
  [⟨7, 0o334411040134220410444203430122033310230123220101222410, 0, 1, 3, 3, [0o00154312670,
    0o01132504671], [0, 1]⟩,
   ⟨7, 0o433411030331220440142404410422031330320122240101232210, 0, 1, 4, 4, [0o10134026571,
    0o11152146370], [0, 1]⟩,
   ⟨7, 0o332333040213410420211402120231044120140431410304131340, 0, 1, 4, 4, [0o20153641270,
    0o30300007516, 0o40302417563, 0o50776314205, 0o30000002067], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o334233040314310440311303140241023120120441310204141220, 0, 1, 3, 2, [0o60667043125,
    0o71200000761, 0o100042063517], [0, 1, 2]⟩,
   ⟨7, 0o322411040124220210222302220142033210220122320101242210, 0, 1, 3, 3, [0o111045306217,
    0o110032416507], [0, 1]⟩,
   ⟨7, 0o141212010213140320213101120312024140210114120302312140, 0, 1, 4, 4, [0o120773642105,
    0o130031420567], [0, 1]⟩]

/-- The networks of the lemmas of part 43 are well formed and occur in no representation. -/
theorem dead43 : ∀ p ∈ lemmas43.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 2), (4, 37), (4, 40), (0, 1), (4, 39), (4, 38), (3, 22), (1, 3), (4, 43), (4, 51),
       (2, 21), (4, 108)])
    (imports :=
      [(8, 0o132442210444432430213122320214133120313334140312413140422214130),
       (8, 0o124442210444432230212413320311333140431332130122431410422141230),
       (8, 0o142433110223231320333132240113434410133424110344414440311434340),
       (4, 0o444000030440000330400003330),
       (8, 0o334414140114442410142423110334433340213132420413333130212234120),
       (8, 0o134333310233333420322113440113344210142442110444414330144142310),
       (8, 0o133432310433222430412214430311434140421422130142221210342131340),
       (4, 0o432000030320000440400002230),
       (8, 0o134341310222313420411233230433142130142341410331124340244412420),
       (8, 0o124222310223322220221313220121424210312241240212241120342132140),
       (8, 0o224243420123121210421213230131224210214311420314221140331123140),
       (8, 0o123211210423113230112334210142224110324112340131142210424423430)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
