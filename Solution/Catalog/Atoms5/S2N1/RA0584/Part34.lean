/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part13
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part20
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part29
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part30
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part31
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part32
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part33

/-!
# The refutation of $584_{1316}$, part 34
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 34. -/
def lemmas34 : List CycleCode.ChunkLemma :=
  [⟨7, 0o124411010224110220114303210124033110230113220101143410, 0, 1, 3, 3, [0o00100526371,
    0o10104531276, 0o20003264157, 0o31103642175, 0o40063021457, 0o50214306725, 0o61054026317,
    0o70617026453, 0o100512764035, 0o110607532164, 0o120116324075], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    10]⟩,
   ⟨7, 0o142411010343110340113202310124034110220114220101123210, 0, 1, 3, 3, [0o131303647012,
    0o141607126430, 0o150771035642, 0o160657643210, 0o170607645321, 0o200771350624,
    0o210110423576, 0o221504760132, 0o230001364207, 0o240770356412, 0o250607302146], [0, 1, 2, 0,
    1, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩]

/-- The networks of the lemmas of part 34 are well formed and occur in no representation. -/
theorem dead34 : ∀ p ∈ lemmas34.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 4), (4, 1), (3, 2), (4, 0), (7, 0), (9, 2), (1, 23), (9, 0), (5, 0), (6, 0), (9, 1),
       (4, 3), (0, 0), (9, 5), (2, 35), (7, 9), (9, 4), (9, 3), (6, 2), (8, 3), (7, 10), (6, 3)])
    (imports :=
      [(7, 0o141331010412210330311201140421042130120421210301121240),
       (7, 0o214112020214210120211303120241013120130121310402141430),
       (7, 0o131221010312310440211401120421022130140241210201131320),
       (7, 0o411212030231210120131201410214021420310121140302123140),
       (8, 0o414121330412121130414133130213112120314213140211214120341413140),
       (8, 0o321142140132112210431121430134112410441311430142113310312211340),
       (8, 0o213121320412131130314144140412112130312213140211412120341312140),
       (8, 0o412131230414131130414132130313113140214413120211414120221413120),
       (8, 0o241312120131313310314131440214141120312143140312113140214412120),
       (7, 0o323333040241120220123104310231041220130414410204211420),
       (8, 0o122314110442141230114422310134342110342113440313333340311242140),
       (7, 0o211321020321130140124101210341041240120213310201411220),
       (7, 0o413113030213210120411204130321014140120121210304121240),
       (8, 0o341231140121142310311221240321121140133411210441321430112214310),
       (8, 0o313431140311134140424114130113231210124413110221414220113123210),
       (8, 0o312132140313113140412412130411314130431412130122131410214141220),
       (8, 0o322422240211124220342112140113331310122212110442214230123142310),
       (8, 0o142214110223131320114232210142324110322113340213422220311442140),
       (7, 0o242411020234420320112302410142033110220132320101242210),
       (7, 0o214214020211440120441403130122021310220131220303332240),
       (8, 0o434243230311212440321213140131321210414321430314121140222143120),
       (7, 0o342343040412120330212102120213042120410312130304214140)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
