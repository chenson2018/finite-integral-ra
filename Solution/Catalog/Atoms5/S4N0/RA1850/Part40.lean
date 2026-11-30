/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part25
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part38
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part39

/-!
# The refutation of $1850_{3013}$, part 40
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 40. -/
def lemmas40 : List CycleCode.ChunkLemma :=
  [⟨5, 0o341200030131000410220001320300021230, 0, 1, 4, 3, [0o01300405312, 0o11500540312,
    0o20500540312, 0o30500504213, 0o40300325041, 0o50300435012, 0o60100410352, 0o70500541023,
    0o100300205341, 0o110200203541], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩]

/-- The networks of the lemmas of part 40 are well formed and occur in no representation. -/
theorem dead40 : ∀ p ∈ lemmas40.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 62), (2, 83), (1, 118), (0, 122), (4, 6), (3, 93), (6, 1), (2, 46), (5, 1), (5, 2)])
    (imports :=
      [(6, 0o332140030412300340321002130210012220300431130),
       (6, 0o342210030321400430123002210210021220300143130),
       (6, 0o443310040231400420132003310310031330200142120),
       (6, 0o412320040223100120413002240210033120300213130),
       (6, 0o121330010224200220423001240230034220100323310),
       (6, 0o312140030313100130432002140320013330200412220),
       (6, 0o123240010333200230142003310310023430200422120),
       (6, 0o434230040124300310323004230210024220100333110),
       (6, 0o221420020412300240413001140330042130100233310),
       (6, 0o212420020142300110433002440430042340100233310)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
