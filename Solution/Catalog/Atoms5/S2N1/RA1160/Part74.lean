/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1160.Base
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part24
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part47
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part53
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part54
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part57
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part63
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part64
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part65
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part68
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part71
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part72

/-!
# The refutation of $1160_{1316}$, part 74
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1160

open Cslib.RelationAlgebra

/-- The lemmas of part 74. -/
def lemmas74 : List CycleCode.ChunkLemma :=
  [⟨6, 0o132440010423100430122002210220034220100312210, 0, 1, 3, 3, [0o01400160243,
    0o10100351460, 0o20100152064, 0o30405162304, 0o40503650241, 0o50100503264, 0o60503652014], [0,
    0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨6, 0o143330010344100340212004320310043140400412130, 0, 1, 2, 2, [0o70300056423,
    0o100300046052, 0o110400263154, 0o71300046523, 0o121500621354, 0o130500642051, 0o140400264053,
    0o150500603415], [0, 1, 2, 1, 3, 4, 5, 6, 7]⟩,
   ⟨6, 0o431410030214100420214001120410033130100113110, 0, 1, 2, 2, [0o160200143625,
    0o170305016342], [0, 1]⟩,
   ⟨6, 0o431440030214100420214001120410033130100313110, 0, 1, 2, 2, [0o200302146503,
    0o210305016342, 0o220300346051], [0, 1, 2]⟩,
   ⟨6, 0o421330030244300220224001320410043230300443140, 0, 1, 2, 2, [0o230204031625,
    0o240300136205, 0o250300516230], [0, 1, 2, 1]⟩,
   ⟨6, 0o213440020421200130134004210310031440300323140, 0, 1, 2, 2, [0o260300546230,
    0o270500630215], [0, 1]⟩,
   ⟨6, 0o421310030422200230222001220340042240300122340, 0, 1, 2, 3, [0o300004520316,
    0o310100423065, 0o310000240356], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 74 are well formed and occur in no representation. -/
theorem dead74 : ∀ p ∈ lemmas74.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas54.map (fun l => (l.n, l.code)),
       lemmas57.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code)),
       lemmas64.map (fun l => (l.n, l.code)),
       lemmas65.map (fun l => (l.n, l.code)),
       lemmas68.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas71.map (fun l => (l.n, l.code)),
       lemmas72.map (fun l => (l.n, l.code))])
    (refs :=
      [(13, 7), (6, 7), (7, 1), (13, 32), (9, 7), (10, 12), (9, 8), (4, 3), (5, 0), (1, 0),
       (0, 44), (13, 16), (13, 20), (2, 20), (13, 41), (13, 42), (11, 35), (13, 43), (3, 12),
       (13, 46), (13, 6), (8, 19), (12, 1), (13, 25), (14, 1), (0, 19)])
    (imports :=
      [(6, 0o312320040313100140212002120210044120300212140),
       (6, 0o423120030413400230441004130410014330400231130),
       (6, 0o321440040244100220212001320310033140300312140),
       (7, 0o412341030422140130224102220122042210230313220101312410),
       (7, 0o242132020342130340421402330211012220220411120302431240),
       (6, 0o432110030223100420123002210220014220400114230),
       (7, 0o241223020324340340244101220222023320110243210404312130),
       (5, 0o413400030224000120430004230200033420), (5, 0o311400040212000120410001130300032140),
       (6, 0o223430020423400230134004210430034430100433410),
       (6, 0o224430020423400230134003210430034430100433410),
       (6, 0o232320020411400430143002110430041330300234440),
       (6, 0o431420030421400430113001210420031130400234230),
       (6, 0o244230020213400320413003130410024130400434130),
       (7, 0o113211010312330140221304120324022240220141220101443210),
       (7, 0o143341010123110310213304220422044130220314220101142210),
       (7, 0o412112030323110140231202220224014420430111230302123440),
       (7, 0o443341030123110310213304220422044130220314220101142210),
       (6, 0o224410020313400240212003120310034140400132130),
       (7, 0o324243040342140240212203320234022120220312420104323210),
       (6, 0o223340020324200240222004220110043210400322130),
       (6, 0o341230040232300320242001420210022320400442130),
       (6, 0o223140020324200240222004220110013210400322130),
       (6, 0o123210010413100230143004110340024340300114340),
       (7, 0o322423040112340210423102130242032220230244320404312430),
       (6, 0o242130020243100320212002320210014120400412130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead54 <|
      CycleCode.dead_cons dead57 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead64 <|
      CycleCode.dead_cons dead65 <|
      CycleCode.dead_cons dead68 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead71 <|
      CycleCode.dead_cons dead72 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1160
