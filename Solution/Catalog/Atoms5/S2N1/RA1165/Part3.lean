/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1165.Base
public import Solution.Catalog.Atoms5.S2N1.RA1165.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1165.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1165.Part2

/-!
# The refutation of $1165_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1165

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o213100020413000130120004110400014230, 0, 1, 1, 1, [0o00500521304, 0o10100231054,
    0o20400053140, 0o30400050324, 0o40000230145, 0o51400050324, 0o60100231054], [0, 1, 2, 3, 4, 5,
    2, 6]⟩,
   ⟨5, 0o113100010224000120330004240100013410, 0, 1, 2, 4, [0o70100130452], [0]⟩,
   ⟨5, 0o223100020421000230230004220400011430, 0, 1, 2, 2, [0o100200412530], [0]⟩,
   ⟨5, 0o144100010223000320440003230100014310, 0, 1, 2, 3, [0o110000031425], [0]⟩,
   ⟨5, 0o114100010434000130330003440100013410, 0, 1, 3, 2, [0o21100041053, 0o120100123054,
    0o130100013452, 0o140100103254, 0o151100040253], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o413300030233000120420004430100044210, 0, 1, 3, 2, [0o160000430125], [0]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (2, 3), (1, 3), (1, 2), (2, 0), (1, 1), (2, 2), (2, 4), (2, 5), (2, 6), (2, 9),
       (2, 8), (0, 12), (1, 4), (2, 12)])
    (imports :=
      [(6, 0o414120030132100110144003410320012340100213210),
       (6, 0o312310040133200110414002430110044110300123140),
       (5, 0o312100040123000110440002230100014310), (5, 0o134400010421000430420003230100031210),
       (6, 0o321140040312200240311001140410012130300321140),
       (5, 0o124400010321000240320003240100031210),
       (6, 0o312410040134200110414002430110033110400123130),
       (6, 0o214340020411200130124003110310041240100323110),
       (6, 0o321210040222400220433001230320022440100134210),
       (6, 0o411320030212100120334001140440042430100213310),
       (6, 0o441230030331100340411001430310021140400411130),
       (6, 0o131340010432400430144001410210042320100333110),
       (6, 0o144230010343100340441003330110024310400411130),
       (5, 0o114100010344000140240003320100013310),
       (6, 0o433120030332100440123004410320012240100214210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1165
