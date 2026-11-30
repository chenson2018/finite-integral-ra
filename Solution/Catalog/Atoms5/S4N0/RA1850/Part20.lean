/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part13
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part19

/-!
# The refutation of $1850_{3013}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨5, 0o213100020214000120320003130300014230, 0, 1, 3, 4, [0o00500530214, 0o10400150432,
    0o20500530214, 0o30500510432, 0o40100130254], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o443300040343000430310003430100033110, 0, 1, 4, 4, [0o50300405132, 0o60400054312,
    0o70400053241, 0o100400054312, 0o110400054312, 0o120300305241, 0o120300405132,
    0o130400053421], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (1, 0), (0, 0), (4, 0), (7, 0), (7, 7), (6, 36), (7, 8), (5, 50), (6, 37), (7, 9),
       (2, 1)])
    (imports :=
      [(6, 0o331410030421200340231001220310041330300121130),
       (6, 0o433130040333100330142003310210013420200312120),
       (6, 0o431410040421200340231001220310041330300121130),
       (6, 0o431330040331300330142001310210031420200332120),
       (6, 0o133430010423200340231003220310043330300321130),
       (6, 0o333440030413100340413003140430043140300413330),
       (6, 0o433110040414300340434003140430014340300134330),
       (6, 0o431310040331400330344001330430031440300144330),
       (6, 0o433110040334300330434003340430014340300134330),
       (6, 0o433110040434300340434003340430014340300134330),
       (6, 0o313440030413100140434003140430043340300414330),
       (5, 0o334400030434000340430004340300044330)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
