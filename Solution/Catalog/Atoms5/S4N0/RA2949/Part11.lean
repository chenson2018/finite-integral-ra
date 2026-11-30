/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2949.Base
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part6
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part10

/-!
# The refutation of $2949_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2949

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o413400040411000140410003140200041120, 0, 1, 3, 4, [0o00500534102, 0o10200013542,
    0o20000231405, 0o30300005231, 0o40100034250, 0o50400354120, 0o30300005342, 0o60100124053,
    0o70100124053], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨5, 0o143400010142000410210003420100042110, 0, 1, 1, 4, [0o100500524310, 0o110500521043,
    0o120100031450, 0o130500504132, 0o140500504132, 0o150500524310, 0o160500521043,
    0o170500521043, 0o200100034152, 0o210300035142], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
   ⟨5, 0o344100030142000410310004430100012110, 0, 1, 4, 3, [0o220400254310, 0o120200031540,
    0o230000024315, 0o240000024315], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 1), (0, 1), (7, 0), (1, 0), (6, 0), (5, 2), (3, 3), (2, 4), (7, 4), (5, 9), (4, 1),
       (7, 5), (7, 6), (7, 7), (5, 10), (5, 11), (2, 22), (7, 8), (5, 35), (7, 28), (7, 29)])
    (imports :=
      [(6, 0o124310010411400240341004130240031420100141410),
       (5, 0o143400010144000410410003440100044110),
       (6, 0o441110040141200410324001430420011240300124230), (4, 0o144000010440000440100004410),
       (5, 0o441100040114000410410001140300014130),
       (6, 0o141410010244300420314001430420044140100134210),
       (6, 0o432410040114400310414002140310044130400144140),
       (6, 0o432410040114400310444002140310044430400144140),
       (6, 0o221410020412100240134001110420042340100114210),
       (6, 0o241130020214100420134001110420014340100314210),
       (5, 0o413200040341000130240003420100021410),
       (6, 0o114420010412100140314004130420042140100214210),
       (6, 0o124420010412100240314004130420042140100214210),
       (6, 0o321410030412100240134001110420042340100114210),
       (6, 0o341410030214100420134001110420044340100114210),
       (6, 0o341140030214100420134001110420014340100414210),
       (6, 0o241110020144100410324001430420014240300114230),
       (6, 0o211410020441100140443001440320041430400113240),
       (6, 0o241310020113400410341001130420033440100141210),
       (6, 0o112140010413200140341002130420013440300421230),
       (6, 0o112140010413200140342002130420013440300422230)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2949
