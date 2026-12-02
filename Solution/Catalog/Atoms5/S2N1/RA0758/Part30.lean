/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part28
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part29

/-!
# The refutation of $758_{1316}$, part 30
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 30. -/
def lemmas30 : List CycleCode.ChunkLemma :=
  [⟨6, 0o144320010214300320241003120130043310100241410, 0, 1, 2, 2, [0o00504603251], [0]⟩,
   ⟨6, 0o421110030233400220222001420340014240300132340, 0, 1, 4, 2, [0o10300256140,
    0o20100213560, 0o30100021560, 0o31100001562], [0, 1, 2, 3]⟩,
   ⟨6, 0o431210030143100410243001320430024330400114430, 0, 1, 2, 2, [0o40400163540], [0]⟩,
   ⟨6, 0o321440040413100230214001120310034140100313110, 0, 1, 2, 2, [0o50500634150,
    0o60500634150], [0, 1]⟩,
   ⟨6, 0o231310020141300410234001320340041440300143340, 0, 1, 2, 2, [0o70606340251,
    0o100300146025], [0, 1]⟩]

/-- The networks of the lemmas of part 30 are well formed and occur in no representation. -/
theorem dead30 : ∀ p ∈ lemmas30.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (3, 3), (1, 4), (2, 0), (3, 5), (3, 1), (0, 82), (4, 4), (1, 7)])
    (imports :=
      [(7, 0o132114010224120420142102210234013320310112440303213140),
       (6, 0o113440010414100130213004120430033130400314430),
       (6, 0o321340040212300220212001120210042120300342140),
       (5, 0o313400040123000110310004240300034140),
       (6, 0o232440020244200420413002330410033130100324110),
       (6, 0o342320040312400340341002140310042340400231130),
       (6, 0o222120020312400240341002140310012340400231130),
       (7, 0o222142020142430210342102340314012340130332110302413440),
       (6, 0o123440010334200240214004420310033140100323110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
