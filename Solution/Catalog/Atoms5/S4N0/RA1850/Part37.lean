/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part9
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part14
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part17
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part26
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part27
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part36

/-!
# The refutation of $1850_{3013}$, part 37
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 37. -/
def lemmas37 : List CycleCode.ChunkLemma :=
  [⟨5, 0o333100030221000320130003210200011320, 0, 1, 2, 4, [0o00500512340, 0o10200031540,
    0o20400251304, 0o30300345120, 0o40200023504, 0o50000043125, 0o60200021503, 0o70500523014,
    0o100300435120], [0, 1, 2, 3, 4, 5, 6, 6, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 37 are well formed and occur in no representation. -/
theorem dead37 : ∀ p ∈ lemmas37.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 4), (5, 0), (4, 5), (6, 1), (1, 0), (3, 20), (2, 1), (0, 70), (6, 2)])
    (imports :=
      [(6, 0o421120040123200210233001220310013330100223110),
       (5, 0o213100020432000140320003330100012210),
       (6, 0o212330020422100140223002220130032210100313310),
       (6, 0o322210030333100230422002340120023210300112230),
       (5, 0o223300020413000240210003120100033110),
       (6, 0o112320010333300130224002320140033210200234420),
       (5, 0o133200010422000340210003220100022110),
       (6, 0o322410030231300220123002310210041220300133130),
       (6, 0o333310030222100320432003240120032310300112230)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
