/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part6

/-!
# The refutation of $739_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨6, 0o233230020131200410442004430420021330300422240, 0, 1, 3, 3, [0o00100123564,
    0o10100521364, 0o20200253641, 0o30200253614, 0o40200352614, 0o50300526314, 0o60300206341,
    0o70400364152], [0, 1, 2, 3, 4, 5, 6, 6, 7]⟩,
   ⟨6, 0o242420020441200330311002340430031130300221440, 0, 1, 1, 3, [0o100200021643,
    0o110500613205, 0o120400061234, 0o130500632145, 0o140300316205], [0, 1, 2, 1, 3, 4]⟩,
   ⟨6, 0o312310040412200130432002130310042440100122110, 0, 1, 4, 4, [0o130100251364,
    0o150300036245], [0, 1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 11), (5, 2), (1, 26), (4, 8), (4, 9), (4, 10), (0, 12), (1, 45), (2, 27), (1, 32),
       (2, 28), (5, 4), (1, 31), (2, 39)])
    (imports :=
      [(6, 0o332410040341400440411002330120031110200131220),
       (6, 0o323420040431400230341004440110031310200231120),
       (6, 0o431440030312200440314001140130032110100323410),
       (6, 0o431440030342200440341001340310032340100321110),
       (6, 0o443410030312200340144004110320032340100123210),
       (6, 0o343220040134400310432004430410023430100232110),
       (6, 0o233440020322400440413004230140032110100334310),
       (6, 0o314440040431400130123003410230031220300334440),
       (6, 0o441210030413400330411001130120024110400131230),
       (6, 0o321130040133300210313001440320014140200444220),
       (6, 0o144120010312200340311003140430012130300221440),
       (6, 0o233110020313300440432004130130014410200142420),
       (6, 0o123130010433300230313004440320014140200444220),
       (6, 0o241210020443100330411001330120024110400111230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
