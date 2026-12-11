/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2592
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2620
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2640
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2644
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2648
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2651
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2652

/-!
# The refutation of $1891_{3013}$, part 2653
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2653. -/
def lemmas2653 : List CycleCode.ChunkLemma :=
  [⟨7, 0o143434010441330440334303430444041340320334430104334210, 0, 1, 2, 4, [0o01060153247,
    0o11200043756, 0o20021056347, 0o30771346052, 0o40020136547, 0o50776143052, 0o60364317205,
    0o11200034752, 0o71056240137], [0, 1, 2, 3, 4, 5, 1, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 2653 are well formed and occur in no representation. -/
theorem dead2653 : ∀ p ∈ lemmas2653.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2592.map (fun l => (l.n, l.code)),
       lemmas2620.map (fun l => (l.n, l.code)),
       lemmas2640.map (fun l => (l.n, l.code)),
       lemmas2644.map (fun l => (l.n, l.code)),
       lemmas2648.map (fun l => (l.n, l.code)),
       lemmas2651.map (fun l => (l.n, l.code)),
       lemmas2652.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 0), (0, 6), (7, 0), (4, 2), (1, 13), (2, 24), (5, 1), (3, 6)])
    (imports :=
      [(8, 0o341433130143242410434331440313443330341324130413433440112341110),
       (5, 0o413300040134000110430003340100034310),
       (8, 0o321443130133444210344321330144343410341444430313434430314231130),
       (8, 0o413423140443133140334443430434343340414214340323344130113434210),
       (8, 0o234413320144332310433444440343144330144133410413343440132414110),
       (8, 0o141123310343414430441331440334313430444241340323134430134334210),
       (8, 0o433444140342334330414443440431342140321434330214341220314431130),
       (8, 0o113443410333441130424333340434443240132444310333434330141342310)])
    (CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2592 <|
      CycleCode.dead_cons dead2620 <|
      CycleCode.dead_cons dead2640 <|
      CycleCode.dead_cons dead2644 <|
      CycleCode.dead_cons dead2648 <|
      CycleCode.dead_cons dead2651 <|
      CycleCode.dead_cons dead2652 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
