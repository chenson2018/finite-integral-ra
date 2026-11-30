/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part9
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part14
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part26
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part27
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part32

/-!
# The refutation of $1850_{3013}$, part 33
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 33. -/
def lemmas33 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211200020131000110330001330200021320, 0, 1, 4, 2, [0o00200010532, 0o10200030514,
    0o21000043215, 0o20300025431, 0o30100310254, 0o40000320415, 0o51300035042], [0, 0, 1, 2, 3, 4,
    5, 1, 6]⟩]

/-- The networks of the lemmas of part 33 are well formed and occur in no representation. -/
theorem dead33 : ∀ p ∈ lemmas33.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 1), (2, 1), (5, 1), (3, 3), (4, 0)])
    (imports :=
      [(5, 0o223300020413000240210003120100033110), (5, 0o133200010422000340210003220100022110),
       (5, 0o311300030122000110210001220300032130),
       (6, 0o311220030232100120342001330310022430200212120),
       (6, 0o112320010313300130224002120140033210200234420),
       (5, 0o213100020432000140320003330100012210)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
