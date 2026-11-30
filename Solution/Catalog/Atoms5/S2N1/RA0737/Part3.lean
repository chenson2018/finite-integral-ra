/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0737.Base
public import Solution.Catalog.Atoms5.S2N1.RA0737.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0737.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0737.Part2

/-!
# The refutation of $737_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA737

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o423100030341000240310004340100011110, 0, 1, 1, 2, [0o00400351420], [0]⟩,
   ⟨5, 0o334100040241000420410003330100011110, 0, 1, 4, 2, [0o10100031250, 0o20100413250,
    0o30100413250, 0o20100412350, 0o30100412350], [0, 0, 1, 2, 3, 4]⟩,
   ⟨5, 0o424100030342000240410003330100012110, 0, 1, 4, 4, [0o40100314250], [0]⟩,
   ⟨5, 0o324100040431000230410003430400011130, 0, 1, 1, 2, [0o50100314250], [0]⟩,
   ⟨5, 0o334400040241000420410003330100031110, 0, 1, 4, 2, [0o10100031250, 0o60100432051,
    0o60100423051], [0, 0, 1, 2]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 2), (2, 1), (2, 2), (2, 3), (2, 4), (0, 12)])
    (imports :=
      [(6, 0o443310030244100320441004330210043320100111110),
       (5, 0o421100030321000240110001210300011140),
       (6, 0o433110030332100440221004420110012210300111140),
       (6, 0o433210030332100440221004420110022210300111140),
       (6, 0o433420030333100440231004420310034440300211140),
       (6, 0o344310040332400340241003420410042330100131110),
       (6, 0o334140040212400420114003110410012130200333120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA737
