/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part2

/-!
# The refutation of $1019_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o312400040113000110410002130400034130, 0, 1, 1, 1, [0o00400154230, 0o10000342105], [0,
    1]⟩,
   ⟨5, 0o314300040342000140310003340100042110, 0, 1, 4, 1, [0o20300415302, 0o30100341052], [0,
    1]⟩,
   ⟨5, 0o114400010211000120110003110400031130, 0, 1, 1, 4, [0o40100041052, 0o50200104532,
    0o60300415032], [0, 1, 2]⟩,
   ⟨5, 0o334400040211000420110003110400031130, 0, 1, 1, 4, [0o70300045012, 0o100200104532,
    0o110300415032], [0, 1, 2]⟩,
   ⟨5, 0o441300030241000320110001310400041130, 0, 1, 4, 4, [0o120100312450, 0o130300105342], [0,
    1]⟩,
   ⟨5, 0o341400040131000310420001430300031240, 0, 1, 2, 3, [0o140100241350, 0o150100014350,
    0o151100041350], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (1, 0), (1, 2), (1, 3), (0, 0), (1, 4), (1, 5), (0, 2), (1, 6), (1, 7), (1, 8),
       (1, 9), (1, 10), (0, 4)])
    (imports :=
      [(6, 0o123140010423100230134004210110014410300313140),
       (6, 0o411320030124100110413001230410043130100214110),
       (6, 0o423310030131400210131004410230041420100131410),
       (6, 0o442330030433100330114002410410044130200413120),
       (5, 0o443100030431000330110004410200011120),
       (6, 0o433110030311100440211004120330011140200111420),
       (6, 0o434110030341100440133003310110011410200114120),
       (5, 0o344300040142000310310003340100042110),
       (6, 0o433110030311100440233004120330011440200114420),
       (6, 0o434330030341100440133003310110041410200414120),
       (6, 0o423310030113400210311004140230044120300131440),
       (6, 0o433110030414100430232004120320013440400112230),
       (6, 0o341220040131400310443001430310021340200234120),
       (5, 0o144300010334000340310003440200043120)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
