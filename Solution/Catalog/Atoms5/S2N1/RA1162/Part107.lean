/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part66
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part72
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part81
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part82
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part87
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part88
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part93
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part99
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part103
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part104
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part105
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part106

/-!
# The refutation of $1162_{1316}$, part 107
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 107. -/
def lemmas107 : List CycleCode.ChunkLemma :=
  [⟨7, 0o312142040432120130342202440322012340220312220402222230, 0, 1, 4, 1, [0o00000006307,
    0o10406573240, 0o20000635427, 0o30000653427], [0, 1, 2, 3]⟩,
   ⟨7, 0o222224020434210230314202440231023120130223410203121420, 0, 1, 2, 2, [0o40300007651,
    0o50300007651, 0o40100005071, 0o60105361472, 0o40100002176, 0o00300007160, 0o71006214537], [0,
    1, 2, 3, 4, 1, 2, 5, 6, 0, 1, 2]⟩,
   ⟨7, 0o221313020242340220344201340143042310410143330204324120, 0, 1, 2, 2, [0o40300007465,
    0o101106120574, 0o40300007564, 0o00300007041, 0o50300007654, 0o110607025431, 0o120607052413,
    0o130607025413, 0o140100512673], [0, 1, 2, 3, 4, 3, 5, 6, 7, 0, 8]⟩,
   ⟨7, 0o122442010422120230421202230134032210310311440402223130, 0, 1, 2, 2, [0o50300007640,
    0o40100002074, 0o150500754630, 0o00300007630, 0o150400574630, 0o00300007054, 0o00100004076,
    0o00100006074, 0o40300007640], [0, 1, 1, 0, 1, 2, 3, 4, 3, 0, 5, 0, 6, 7, 0, 5, 8, 0, 6, 2,
    3]⟩,
   ⟨7, 0o222441020413320230213402120213034120310344140101234110, 0, 1, 2, 2, [0o50300007643,
    0o40100004273, 0o00000006437, 0o160100213074, 0o40100006075, 0o40300007463, 0o171406372041],
    [0, 1, 2, 3, 4, 3, 5, 6]⟩,
   ⟨7, 0o424241030441310230123403310231021220130344410201131420, 0, 1, 2, 2, [0o50300007642,
    0o40100004372, 0o40300007462, 0o200402176430, 0o00100004276, 0o00000006427, 0o160100352074],
    [0, 1, 2, 3, 2, 3, 0, 4, 5, 6]⟩,
   ⟨7, 0o422414030414230230214302120231033120130123410103441410, 0, 1, 2, 2, [0o50300007643,
    0o40100004273, 0o00000006437, 0o160100203174, 0o40300007463, 0o200403576421, 0o171406372140,
    0o00100004376], [0, 1, 2, 3, 2, 3, 4, 5, 4, 6, 0, 7]⟩,
   ⟨7, 0o231312020124320410431201230214043420410141130202223120, 0, 1, 2, 2, [0o50300007650,
    0o40100004170, 0o210400071524, 0o00300007015, 0o40300007560, 0o221400071425, 0o230100051674,
    0o40100006170, 0o240506715304], [0, 1, 2, 3, 1, 4, 5, 6, 7, 8]⟩,
   ⟨7, 0o312232040223310120221402220143024210410441330102134110, 0, 1, 2, 2, [0o50300007543,
    0o40100003274, 0o00100005374, 0o40100002076, 0o251500742160, 0o161100214073, 0o40300007354,
    0o170405472031, 0o00000004357], [0, 0, 1, 2, 3, 2, 4, 5, 6, 6, 7, 0, 0, 8]⟩]

/-- The networks of the lemmas of part 107 are well formed and occur in no representation. -/
theorem dead107 : ∀ p ∈ lemmas107.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas66.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas72.map (fun l => (l.n, l.code)),
       lemmas81.map (fun l => (l.n, l.code)),
       lemmas82.map (fun l => (l.n, l.code)),
       lemmas87.map (fun l => (l.n, l.code)),
       lemmas88.map (fun l => (l.n, l.code)),
       lemmas93.map (fun l => (l.n, l.code)),
       lemmas99.map (fun l => (l.n, l.code)),
       lemmas103.map (fun l => (l.n, l.code)),
       lemmas104.map (fun l => (l.n, l.code)),
       lemmas105.map (fun l => (l.n, l.code)),
       lemmas106.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (11, 0), (13, 0), (13, 1), (2, 1), (0, 0), (13, 2), (5, 12), (9, 30), (7, 11),
       (6, 4), (7, 12), (13, 4), (13, 11), (13, 13), (12, 3), (3, 26), (13, 14), (11, 5), (10, 0),
       (8, 33), (1, 9)])
    (imports :=
      [(4, 0o222000020220000220400002230),
       (7, 0o332112040132420410222302420342012240320132340202242220),
       (7, 0o222224020231110220443302430421021330430214230303141440),
       (7, 0o222224020321120240342102240433021330430212430303214440),
       (4, 0o122000010220000220200002220), (4, 0o222000020220000220200002220),
       (7, 0o322434040234420220221202420321033240310431240203221120),
       (7, 0o222224020114230210423202130441023230430224330203421420),
       (7, 0o144232010423240330122403210422024230220422220102332210),
       (7, 0o242112020132420310231402420243012420340131340402234330),
       (7, 0o214421020312240140223403120341032240430224330301331440),
       (7, 0o242421020132240310234102420234032420430223430301313440),
       (6, 0o322240040312300240431002130410022430200341120),
       (6, 0o441220030412200330242001120220022320400222230),
       (6, 0o321210040112400210342001140230022320200132420),
       (7, 0o243123020224210320421204230114013210410221130404123130),
       (7, 0o122223010234420220413202430241023120140234310104221310),
       (6, 0o222120020212300220431002130410012430400241130),
       (6, 0o222120020233100220143002410410014330400214130),
       (6, 0o222220020321100240121002210430021230400211430),
       (7, 0o312123040232240120412102430221012120430222230204311420),
       (6, 0o322120040211300220321002140310011240200241120)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead66 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead72 <|
      CycleCode.dead_cons dead81 <|
      CycleCode.dead_cons dead82 <|
      CycleCode.dead_cons dead87 <|
      CycleCode.dead_cons dead88 <|
      CycleCode.dead_cons dead93 <|
      CycleCode.dead_cons dead99 <|
      CycleCode.dead_cons dead103 <|
      CycleCode.dead_cons dead104 <|
      CycleCode.dead_cons dead105 <|
      CycleCode.dead_cons dead106 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
