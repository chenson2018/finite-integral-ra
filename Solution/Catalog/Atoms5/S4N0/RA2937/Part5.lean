/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2937.Base
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part4

/-!
# The refutation of $2937_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2937

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o322430030434300240411002340110044110200331120, 0, 1, 1, 4, [0o00300006514], [0]⟩,
   ⟨6, 0o322430030434300240431002340110044310200331120, 0, 1, 1, 4, [0o00300006514], [0]⟩,
   ⟨6, 0o322430030434300240411002340210044120200331120, 0, 1, 1, 4, [0o00300006514], [0]⟩,
   ⟨6, 0o322430030434300240431002340210044320200331120, 0, 1, 1, 4, [0o00300006514], [0]⟩,
   ⟨6, 0o334430030324300330411004240110044110200331120, 0, 1, 1, 4, [0o00300006514], [0]⟩,
   ⟨6, 0o323430030434300240411003340210044120200331120, 0, 1, 1, 4, [0o00300006514], [0]⟩,
   ⟨6, 0o343430030234300420431003340110044310200331120, 0, 1, 1, 4, [0o00300006514], [0]⟩,
   ⟨6, 0o323430030434300240431003340210044320200331120, 0, 1, 1, 4, [0o00300006514], [0]⟩,
   ⟨6, 0o442110040421100440343002230430011440200113320, 0, 1, 1, 4, [0o00300006312], [0, 0]⟩,
   ⟨6, 0o442310040421100440343002230430031440200113320, 0, 1, 1, 4, [0o00300006312], [0, 0]⟩,
   ⟨6, 0o434430040434100340143004310420044440100313210, 0, 1, 4, 4, [0o10300036250,
    0o00100005360, 0o20400063412, 0o00300006412], [0, 1, 0, 1, 2, 1, 3, 1]⟩,
   ⟨6, 0o441340040334400430344001330210034420400444140, 0, 1, 3, 4, [0o30200035642,
    0o40100005163, 0o30200045632, 0o40100005164, 0o40100004365, 0o50100435160], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨6, 0o343440030134400410443003340110044410400443140, 0, 1, 1, 4, [0o60000435016,
    0o20400064013, 0o40100005460, 0o40300006321, 0o70300056042, 0o70300046052], [0, 1, 2, 3, 2, 4,
    5, 2]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (3, 1), (1, 2), (3, 2), (4, 1), (0, 7), (2, 14), (3, 5)])
    (imports :=
      [(4, 0o343000030430000440400003340), (5, 0o413300040114000110420003140300034230),
       (5, 0o414300040441000140430004440400031340), (5, 0o413300040141000110420003440300031230),
       (4, 0o344000030440000440100004410), (6, 0o344440030444400440344004430440044440300444430),
       (6, 0o134430010434300340441004340410044440400331140),
       (5, 0o443300040114000410410003140300034130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2937
