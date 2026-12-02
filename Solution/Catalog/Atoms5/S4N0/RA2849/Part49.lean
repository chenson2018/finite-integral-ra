/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part38
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part42
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part44
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part47

/-!
# The refutation of $2849_{3013}$, part 49
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 49. -/
def lemmas49 : List CycleCode.ChunkLemma :=
  [⟨6, 0o222230020332100230324002330240022220100314410, 0, 1, 4, 4, [0o00001034526,
    0o10005013426, 0o00001024536, 0o10005012436, 0o20001035246, 0o30100032564, 0o40100043261], [0,
    1, 2, 3, 4, 5, 6, 6]⟩,
   ⟨6, 0o423340040344300230443003440310034430200433120, 0, 1, 3, 3, [0o50501620435,
    0o60501624053, 0o70401260435, 0o100002540316], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 49 are well formed and occur in no representation. -/
theorem dead49 : ∀ p ∈ lemmas49.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 35), (4, 36), (4, 37), (2, 81), (0, 6), (3, 2), (4, 45), (4, 46), (1, 37)])
    (imports :=
      [(7, 0o122224010413440240323302130233023220210243320104433110),
       (7, 0o322224030141440210222402420333021230330242330104443310),
       (7, 0o122224010434140240233302320221024320330213230104431310),
       (6, 0o443410040323300430233003220420043340100133210),
       (5, 0o333200030332000330320003330400022240),
       (7, 0o332443030332110330144302310334042430340414330203134420),
       (7, 0o334234030313120330413404140343023130430313440204243320),
       (7, 0o332443030314430330312202130334044130340442330203324420),
       (7, 0o341433030442310440334201430323042330420334240303123230)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
