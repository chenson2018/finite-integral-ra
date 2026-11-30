/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part2

/-!
# The refutation of $1688_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o312240030413100140342002130420023440200412220, 0, 1, 2, 2, [0o00100002160,
    0o00100005061, 0o10200005620], [0, 1, 2, 1]⟩,
   ⟨6, 0o112430010412100140321002130120042210400311240, 0, 1, 2, 2, [0o20300326415,
    0o30200005602], [0, 1]⟩,
   ⟨6, 0o312430030414200140412002140210044120400322140, 0, 1, 2, 2, [0o40300046250,
    0o30300006521, 0o10100001460], [0, 1, 2]⟩,
   ⟨6, 0o231340020213100320324001130210033220400414140, 0, 1, 2, 2, [0o50300046215,
    0o60300006453, 0o10100000361], [0, 1, 2]⟩,
   ⟨6, 0o231130020314200330312001130210014120400322140, 0, 1, 2, 2, [0o10100001460], [0]⟩,
   ⟨6, 0o323220030322200230232003220320022330200222220, 0, 1, 3, 3, [0o70000015406,
    0o100000054306, 0o100000045206, 0o60100005260, 0o60100004360], [0, 1, 2, 3, 4, 3]⟩,
   ⟨6, 0o323220030322200230233003220330022330200223320, 0, 1, 2, 3, [0o60100005461,
    0o60300006530, 0o60300006420], [0, 1, 2]⟩,
   ⟨6, 0o321420030311200230312001130210041120400222140, 0, 1, 2, 2, [0o10100001560], [0]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 2), (2, 1), (0, 2), (2, 0), (1, 4), (1, 6), (2, 3), (1, 7), (1, 8)])
    (imports :=
      [(4, 0o422000040220000220200002220), (4, 0o424000040420000240200004220),
       (6, 0o344210030411200440321004130210021220400121140), (4, 0o232000020240000320200002420),
       (5, 0o213200020312000130210003120300022130), (5, 0o313200030321000130210003220300021130),
       (4, 0o322000030220000220300002230), (5, 0o222300020321000230210002220300031130),
       (5, 0o322300030321000230210002220300031130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
