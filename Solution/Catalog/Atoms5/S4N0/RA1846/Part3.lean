/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1846.Base
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part2

/-!
# The refutation of $1846_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1846

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o422100040244000220440002440100014410, 0, 1, 3, 1, [0o00000403215, 0o10500523041,
    0o20400354021, 0o30100432150], [0, 1, 2, 3]⟩,
   ⟨5, 0o244400020444000440110004410200044120, 0, 1, 1, 4, [0o40100243150], [0]⟩,
   ⟨5, 0o224400020424000240420004240100044210, 0, 1, 3, 3, [0o50000304215, 0o60100030452,
    0o50000214305, 0o60100021453, 0o60100003254, 0o70000103245], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o224400020424000240420004240200044220, 0, 1, 3, 3, [0o100000304215, 0o60100014052,
    0o100000214305, 0o60100004153, 0o60100003254, 0o110100432150], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o422300040223000220410002240300033130, 0, 1, 4, 3, [0o120400154032, 0o120400153042,
    0o130300125043], [0, 1, 2]⟩,
   ⟨5, 0o332100030432000340320002330200012220, 0, 1, 4, 4, [0o140400054231, 0o140400054321], [0,
    1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 3), (2, 1), (2, 2), (2, 4), (2, 5), (1, 2), (0, 9), (2, 6), (0, 12), (2, 7),
       (2, 8), (2, 9)])
    (imports :=
      [(6, 0o142210010441300440243002420430021440100133310),
       (6, 0o333310030242400320444003440110032410200144120),
       (6, 0o444240040134100410122004310410024240400412140),
       (6, 0o422210040244400220444002440110024410300144130),
       (6, 0o441310040243400420434001440420033340100144210),
       (6, 0o424230040421300240241004220410021440300331130),
       (5, 0o423400040432000240320003330100042210),
       (6, 0o124430010424300240423004240230044220300333330),
       (6, 0o424230040422300240241004220410022440300331130),
       (6, 0o224340020423400240432004240320033330300442230),
       (6, 0o323240030341300230342003430310021430200432120),
       (6, 0o433220040312200330433003140330022330400223340),
       (6, 0o412220040414400140332002130430024340300242330)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1846
