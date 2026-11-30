/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part9
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part10

/-!
# The refutation of $1803_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨7, 0o141214010214120420413101140414024140310113130404214140, 0, 1, 4, 2, [0o00000523647,
    0o10100526374], [0, 1]⟩,
   ⟨7, 0o124112010421140240144104210441011440140114410302411430, 0, 1, 4, 4, [0o00000632547,
    0o10100635274], [0, 1]⟩,
   ⟨7, 0o321441030141120210411201440431041140120411310201221220, 0, 1, 3, 2, [0o20000624537],
    [0]⟩,
   ⟨7, 0o414112040213410120411204140431013140120141310302121230, 0, 1, 3, 2, [0o20000564237],
    [0]⟩,
   ⟨7, 0o434211040111220310114404110144021110440124440101244410, 0, 1, 2, 4, [0o30200632710,
    0o40005302617, 0o30300037561, 0o00001563207, 0o10101562370], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o214331020311220130423104140134031210330323330401214340, 0, 1, 4, 2, [0o50500705634,
    0o60400074562, 0o61400074265, 0o51500702634, 0o70100006175, 0o71300007162], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 1), (3, 0), (3, 3), (2, 0), (1, 11), (4, 0), (4, 1), (0, 0)])
    (imports :=
      [(7, 0o214414020411220140421204140142041210420121440204222220),
       (7, 0o214441020411420140242104120124041410240442220201214420),
       (7, 0o122213010423120240114202210142023110420114440203222220),
       (6, 0o422110040114400210144002110420014440100144210),
       (7, 0o121421010414410240411201140241044120130241410401121340),
       (6, 0o412120040214100120213002120410014140400213140),
       (6, 0o412130040213100120312002130210013120300312130), (4, 0o322000030220000220200002220)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
