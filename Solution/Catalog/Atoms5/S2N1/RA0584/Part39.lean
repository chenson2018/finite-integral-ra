/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part12
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part29
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part31
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part38

/-!
# The refutation of $584_{1316}$, part 39
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 39. -/
def lemmas39 : List CycleCode.ChunkLemma :=
  [⟨7, 0o222433020421210230121202210213031220410421130304124140, 0, 1, 3, 3, [0o00776421503,
    0o10100006273, 0o20451274630, 0o30667210345, 0o11100002673, 0o40776301245, 0o50100006573], [0,
    1, 2, 1, 3, 4, 5, 6]⟩,
   ⟨7, 0o142342010443420330134102310341044440120333310202211220, 0, 1, 3, 2, [0o60003462517,
    0o70000006327, 0o100212540736], [0, 1, 2]⟩,
   ⟨7, 0o221221020132330210424201430241022220130243310301421440, 0, 1, 3, 3, [0o110221043765,
    0o10100004372, 0o120021430567, 0o130121340576], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 39 are well formed and occur in no representation. -/
theorem dead39 : ∀ p ∈ lemmas39.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 3), (1, 3), (7, 2), (6, 4), (4, 20), (0, 0), (7, 4), (2, 0), (7, 5), (3, 70), (7, 52),
       (5, 45)])
    (imports :=
      [(8, 0o124324410243232220213213320411244130231224120123421410432121230),
       (4, 0o432000030320000440400002230),
       (8, 0o212422120341413140323212340414431230212234120232123120314132440),
       (8, 0o143322210334322340412214430311243140421242130122221210322121240),
       (8, 0o134332310233422420312123440412144130312432140212212120342212140),
       (4, 0o242000020420000330300002240),
       (8, 0o112222310123342110333422240314124440412244130412333130242212120),
       (4, 0o232000020320000440200002220),
       (8, 0o133223310442344430421414330141322210312241340314331140243142120),
       (8, 0o132232210333424440213142420412124130314434140212212120223313120),
       (8, 0o122322410333424240421212430141444210413231330212221120233134120),
       (8, 0o122324210333442240314412440211244120431233130123331410322121240)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
