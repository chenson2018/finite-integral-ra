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
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part22
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part24
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part25
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part28
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part31
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part32
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part37
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part38

/-!
# The refutation of $739_{1316}$, part 39
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 39. -/
def lemmas39 : List CycleCode.ChunkLemma :=
  [⟨7, 0o313434040444230130421104330321033240110421210303411140, 0, 1, 1, 3, [0o00100310576,
    0o10400071064, 0o20100516074, 0o30100005176, 0o40500743506, 0o50400071064, 0o50100063470], [0,
    1, 2, 1, 3, 1, 4, 5, 6]⟩,
   ⟨7, 0o224123020241320220433103330431011430310244440104211110, 0, 1, 4, 4, [0o60200012753],
    [0]⟩,
   ⟨7, 0o244432020241230320431303330413031430130421110102444410, 0, 1, 3, 3, [0o60200002753], [0,
    0]⟩,
   ⟨7, 0o331144040311130440333401140221011420330314240403431430, 0, 1, 1, 4, [0o70500702364,
    0o10400075063, 0o50000064207, 0o100200563712, 0o110000605437, 0o120100032670, 0o130300367042,
    0o60100040376, 0o60300047205, 0o50400075063, 0o50200001725, 0o140607012364], [0, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 5, 10, 11]⟩,
   ⟨7, 0o311141040134330110423301430334013240330344440401443430, 0, 1, 3, 2, [0o50300007654,
    0o30300007154], [0, 1, 1]⟩,
   ⟨7, 0o343231040331210340331404440243021420230421320101134410, 0, 1, 3, 4, [0o120200062750,
    0o150200350721, 0o60100036071, 0o30300007450, 0o160000106437, 0o170400375012, 0o200100163074,
    0o210100014275, 0o220100421570], [0, 1, 1, 2, 3, 3, 2, 4, 0, 5, 5, 6, 7, 8, 8]⟩,
   ⟨7, 0o243133020134330310413304430434013130440444430404443330, 0, 1, 3, 2, [0o230105462073,
    0o30300007154], [0, 1]⟩,
   ⟨7, 0o421333030114330210433301130334043440330444440404443430, 0, 1, 3, 2, [0o30300007153],
    [0]⟩,
   ⟨7, 0o311344040123330110343301240333044340330344440403444430, 0, 1, 3, 2, [0o240200204765,
    0o30300007154], [0, 1]⟩,
   ⟨7, 0o231344020343440440344401340131044310330333440303331440, 0, 1, 3, 1, [0o250100621073,
    0o30100006571, 0o60300057213, 0o50200010723], [0, 1, 2, 3, 3, 3, 3, 3, 3, 1, 1]⟩,
   ⟨7, 0o211443020431420130413301430214031120340334140304243340, 0, 1, 4, 1, [0o30100005071,
    0o50200016724], [0, 0, 0, 0, 0, 0, 0, 1, 1]⟩]

/-- The networks of the lemmas of part 39 are well formed and occur in no representation. -/
theorem dead39 : ∀ p ∈ lemmas39.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 53), (8, 0), (2, 49), (15, 0), (13, 3), (14, 0), (14, 1), (13, 10), (6, 21), (0, 2),
       (10, 0), (9, 8), (4, 20), (13, 17), (13, 18), (12, 27), (13, 16), (9, 29), (3, 24),
       (11, 21), (7, 4), (5, 7)])
    (imports :=
      [(6, 0o213240020324400140413004230140023110100334310),
       (5, 0o312200040341000140310002340100021110),
       (6, 0o243240020434100330411004430110023110200311120), (4, 0o244000020440000330100003310),
       (6, 0o433120030431100430314004440340011140300213340),
       (5, 0o314400040341000140310003340100031110), (5, 0o434400030113000410310003140400034130),
       (6, 0o112210010413300130214002120140024110300143340),
       (7, 0o431134030412110430124101110322012240410413230403112130),
       (6, 0o433120030431100430314004440310011140300213140),
       (5, 0o213100020113000110440004130100014310),
       (6, 0o131420010243100420131001310340034440300211340),
       (7, 0o143221010341330340423404330214021220140244110301433340),
       (6, 0o433240030131200410341004440140021310200321320),
       (6, 0o141330010134300310433001430340043440400444330),
       (6, 0o443420030444100330121004310140033210200211320),
       (6, 0o431310030313400440334001140330044440400133430),
       (6, 0o134310010123200410344003240310044340100123110),
       (6, 0o314440040213300120231003120310034440400341130),
       (7, 0o124313010313340240133303110443044430330144340404344430),
       (6, 0o333440040433400430311004440310034140300331140),
       (6, 0o344210040331100340314003440310021140200113120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
