/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1160.Base
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part24
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part27
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part41
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part44
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part47
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part54
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part59
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part62
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part67
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part69

/-!
# The refutation of $1160_{1316}$, part 72
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1160

open Cslib.RelationAlgebra

/-- The lemmas of part 72. -/
def lemmas72 : List CycleCode.ChunkLemma :=
  [⟨7, 0o223444020421110230233304220222031420430314230403142430, 0, 1, 2, 4, [0o00100436572,
    0o10300207563, 0o20100463571, 0o30100213075, 0o31100123075], [0, 1, 2, 3, 4, 4]⟩,
   ⟨7, 0o322423040112340210423102130242032220230244320404312430, 0, 1, 2, 2, [0o40400574162],
    [0]⟩,
   ⟨6, 0o223130020312400240431004130410012430100431110, 0, 1, 2, 2, [0o50304136052,
    0o60200451623], [0, 1]⟩,
   ⟨6, 0o132230010444100430314002340310023140400413130, 0, 1, 2, 2, [0o70205302614,
    0o100302046135, 0o110100042563, 0o121200014635], [0, 1, 2, 3]⟩,
   ⟨6, 0o141230010143400310214001320210024120400433130, 0, 1, 2, 2, [0o131400264103,
    0o140400062354, 0o150400160245], [0, 1, 2]⟩,
   ⟨6, 0o224120020313100240143003110340014340400214330, 0, 1, 2, 2, [0o130400562014,
    0o160301356420, 0o170606305241], [0, 1, 2]⟩,
   ⟨6, 0o142120010133400310431002430310014440300231140, 0, 1, 2, 2, [0o200203012645,
    0o210500650413], [0, 1]⟩,
   ⟨6, 0o241340020231300320431001430410041430400341130, 0, 1, 2, 2, [0o220300046352,
    0o230400364512], [0, 1]⟩,
   ⟨6, 0o431110030221400420431001230410011430100131110, 0, 1, 2, 2, [0o240500642135,
    0o251500642135], [0, 1]⟩,
   ⟨6, 0o213430020421400130431004230410031430100431110, 0, 1, 2, 2, [0o221300046253,
    0o231400264513], [0, 1]⟩,
   ⟨6, 0o213440020421200130134004210310031440400323130, 0, 1, 2, 2, [0o260300546230,
    0o130400463012], [0, 1]⟩,
   ⟨6, 0o224120020413100230143003110340014340400214330, 0, 1, 2, 2, [0o130400562014,
    0o271300536402], [0, 1]⟩]

/-- The networks of the lemmas of part 72 are well formed and occur in no representation. -/
theorem dead72 : ∀ p ∈ lemmas72.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas54.map (fun l => (l.n, l.code)),
       lemmas59.map (fun l => (l.n, l.code)),
       lemmas62.map (fun l => (l.n, l.code)),
       lemmas67.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 9), (4, 18), (10, 20), (0, 28), (10, 3), (10, 26), (8, 28), (8, 43), (10, 29), (5, 3),
       (6, 6), (10, 10), (0, 42), (10, 0), (1, 41), (2, 17), (9, 31), (10, 15), (7, 10), (10, 5),
       (9, 33), (10, 16), (10, 1), (7, 1)])
    (imports :=
      [(6, 0o223230020424200230214004220310023140100423110),
       (6, 0o341320040213200320211001120220044120300221240),
       (6, 0o223430020323400240212004220210034120400432130),
       (6, 0o423410030243100220212004320210034120400112130),
       (6, 0o213420020321100140322004240220031220400212230),
       (7, 0o231421020421130430412401230224031120410212230301433140),
       (7, 0o341211040223130320123201210234024220430114430301423440),
       (7, 0o332421040432130430123102410233032220220214420301414240),
       (7, 0o132342010123340410344102240221044320120343210402311230),
       (5, 0o413400030224000120430004230200033420),
       (6, 0o412430030421200130431002230310031440300421140),
       (6, 0o342120040122300310431002230310012440400241130),
       (6, 0o213430020343100140213004320310034140100414110),
       (6, 0o242420020232300320134002410310032440100243110),
       (7, 0o312444040224130120324202240222033220110313210403422130),
       (7, 0o224232020321440240231303220421021430130431210302341440),
       (7, 0o134213010412320430424103130242022220240143320104212310),
       (6, 0o421230030211400220341001140310021340400431130),
       (6, 0o421310030422300230222001220340042240100142310),
       (6, 0o423340030212400220213004120310042140300334140),
       (7, 0o231111020422230430212301220431012130410122430401441130),
       (6, 0o232430020212400420341002140310032340300431140),
       (6, 0o223140020324200240222004220110013210400322130),
       (6, 0o242230020244100320222002320110023210400412130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead54 <|
      CycleCode.dead_cons dead59 <|
      CycleCode.dead_cons dead62 <|
      CycleCode.dead_cons dead67 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1160
