/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0731.Base
public import Solution.Catalog.Atoms5.S2N1.RA0731.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0731.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0731.Part5

/-!
# The refutation of $731_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA731

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o412200030122000110110002210400022130, 0, 1, 1, 2, [0o00300405132, 0o10000003045,
    0o20200000531, 0o30100431052], [0, 1, 2, 2, 3]⟩,
   ⟨5, 0o322100040241000220410002330100011110, 0, 1, 4, 2, [0o40200034521, 0o50100231450], [0,
    1]⟩,
   ⟨5, 0o424100030241000220410003330100011110, 0, 1, 1, 3, [0o60500512043, 0o70400152043], [0,
    1]⟩,
   ⟨5, 0o423100030341000240310004340100011110, 0, 1, 4, 4, [0o100300135042, 0o110500540231], [0,
    1]⟩,
   ⟨5, 0o334100040241000420410003330100011110, 0, 1, 4, 2, [0o120300315042, 0o130500541320,
    0o10200001524, 0o140300135042], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 0), (1, 1), (2, 1), (0, 5), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
       (2, 8), (2, 9)])
    (imports :=
      [(6, 0o232410020132100410244002420210032320100113110), (4, 0o233000020210000420400004130),
       (4, 0o123000010320000240200004220), (6, 0o422310030223100220421002230110044210300111140),
       (5, 0o422400030222000220220002220400032230),
       (6, 0o242210020442100330221002320310022240300111140),
       (6, 0o341440040313300340122001110110034210400342130),
       (6, 0o431330030313300440122001110110044210400442130),
       (6, 0o331440040213300420311001140110034110200341120),
       (6, 0o434440030124300410111003210430033130400341430),
       (6, 0o411420030213300120311001140110034110300241140),
       (6, 0o221130020433100230331001440210014420100411110),
       (6, 0o321330040214200220322001140110043210300422140)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA731
