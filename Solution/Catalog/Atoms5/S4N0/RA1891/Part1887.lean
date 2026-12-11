/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part200
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part682
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part777
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part778
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part927
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1081
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1224
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1298
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1390
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1405
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1410
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1513
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1577
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1580
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1632
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1857
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1867
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1875
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1876
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1882
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1885
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1886
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1887
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1887. -/
def lemmas1887 : List CycleCode.ChunkLemma :=
  [⟨8, 0o312213130133144110343432330143123410133113410423443340114313210, 0, 1, 3, 2,
    [0x00780354761, 0x10254703816, 0x20205374861, 0x31556823410, 0x40034621058], [0, 1, 2, 3, 3,
    3, 4, 4, 4]⟩,
   ⟨8, 0o443313440133433410313123330144133110144143410313314430143214110, 0, 1, 3, 2,
    [0x50162715384, 0x60156127384, 0x71210526847, 0x80014652078, 0x91176512384, 0xa0234627815,
    0xb0786524317, 0xc0472384651, 0xd0574821605, 0xe1562850174, 0xf1257264813, 0x100226457831,
    0x111120475186, 0x120471582643, 0x131063245078, 0x141256234871, 0x150157412086], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 16]⟩,
   ⟨8, 0o434313140334131330114444310344334130141114410333344430111431310, 0, 1, 4, 2,
    [0x161174132680, 0x171252764810, 0x180276425801, 0x190542865710, 0x1a0434685701,
    0x1b0257264801, 0x1c0127634085, 0x1d0174062385], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 1887 are well formed and occur in no representation. -/
theorem dead1887 : ∀ p ∈ lemmas1887.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas200.map (fun l => (l.n, l.code)),
       lemmas682.map (fun l => (l.n, l.code)),
       lemmas777.map (fun l => (l.n, l.code)),
       lemmas778.map (fun l => (l.n, l.code)),
       lemmas927.map (fun l => (l.n, l.code)),
       lemmas1081.map (fun l => (l.n, l.code)),
       lemmas1108.map (fun l => (l.n, l.code)),
       lemmas1224.map (fun l => (l.n, l.code)),
       lemmas1298.map (fun l => (l.n, l.code)),
       lemmas1390.map (fun l => (l.n, l.code)),
       lemmas1405.map (fun l => (l.n, l.code)),
       lemmas1410.map (fun l => (l.n, l.code)),
       lemmas1513.map (fun l => (l.n, l.code)),
       lemmas1577.map (fun l => (l.n, l.code)),
       lemmas1580.map (fun l => (l.n, l.code)),
       lemmas1632.map (fun l => (l.n, l.code)),
       lemmas1857.map (fun l => (l.n, l.code)),
       lemmas1867.map (fun l => (l.n, l.code)),
       lemmas1875.map (fun l => (l.n, l.code)),
       lemmas1876.map (fun l => (l.n, l.code)),
       lemmas1882.map (fun l => (l.n, l.code)),
       lemmas1885.map (fun l => (l.n, l.code)),
       lemmas1886.map (fun l => (l.n, l.code))])
    (refs :=
      [(22, 1), (22, 2), (21, 2), (20, 23), (5, 18), (7, 6), (8, 8), (0, 31), (22, 4), (6, 20),
       (17, 24), (18, 1), (17, 25), (13, 19), (10, 29), (14, 29), (19, 26), (9, 23), (2, 2),
       (3, 3), (19, 27), (15, 21), (12, 28), (16, 30), (22, 13), (16, 31), (11, 19), (22, 7),
       (4, 29), (1, 31)])
    (imports :=
      [(8, 0o312211230331141130412332340311421130233112120331431330421343340),
       (8, 0o313424130211233120122333110331441230133222310214331320413343140),
       (8, 0o331134130413214340211331120233313120233321320124133310414333240),
       (8, 0o124343410114433210221244120133234210144441310413323440143424110),
       (8, 0o131334210343132330144111410423233440142314210334313430222122320),
       (8, 0o443131340133114410343333330142413410133313410411132340134343110),
       (8, 0o113413310344313130334243430111444310333134130413121340233443120),
       (8, 0o114423410214413120414434140313144130143244110343143430443313440),
       (8, 0o431313240334132330143411310324234430112113210433344140122122310),
       (8, 0o334141430143424310141244410432313440123441310111222210244433120),
       (8, 0o131314110343243330441311440123333410134121210234433320113134310),
       (8, 0o132212310143334310331142430413123340143131110432313440334413330),
       (8, 0o131344310124433310113141210223234120334443230134313310133424310),
       (8, 0o311344430444313140221331420341334230311431430314131130243331120),
       (8, 0o311443430241413120442431440213441420131442110433143340443341340),
       (8, 0o341421130134144410332411330414444340131212110231444320314141330),
       (8, 0o443121340314133430331143130431114340133211310421311340433413240),
       (8, 0o131442310132144310443141340344342430141413410242414420134431410),
       (8, 0o341143330123344410231311220212413320441431140333432430134141310),
       (8, 0o434143140111343310341124130414211440234431120343414330113224410),
       (8, 0o141443110344134430132141410134344310243412320423314440414433240),
       (8, 0o431322140331414330441131340312331430134241110332112330114334310),
       (8, 0o344132130343414430344214430132113410114344310212122120314114130),
       (8, 0o344123330113144410334414130444113340134214410233444320134114310),
       (8, 0o441331340313313430414341140413333140144334110421133440133434210),
       (8, 0o443144340114133410323243130343114230344413430314323430133414110),
       (8, 0o344131430341434430134134410114211310344344130131314410144324310),
       (8, 0o343114430144313410143333410311314430434133140424131340143334210),
       (8, 0o111433410434113140431331340314144330341311130443134440143311410),
       (8, 0o414133340334341130131444310143314310134331410413443340131434110)])
    (CycleCode.dead_cons dead200 <|
      CycleCode.dead_cons dead682 <|
      CycleCode.dead_cons dead777 <|
      CycleCode.dead_cons dead778 <|
      CycleCode.dead_cons dead927 <|
      CycleCode.dead_cons dead1081 <|
      CycleCode.dead_cons dead1108 <|
      CycleCode.dead_cons dead1224 <|
      CycleCode.dead_cons dead1298 <|
      CycleCode.dead_cons dead1390 <|
      CycleCode.dead_cons dead1405 <|
      CycleCode.dead_cons dead1410 <|
      CycleCode.dead_cons dead1513 <|
      CycleCode.dead_cons dead1577 <|
      CycleCode.dead_cons dead1580 <|
      CycleCode.dead_cons dead1632 <|
      CycleCode.dead_cons dead1857 <|
      CycleCode.dead_cons dead1867 <|
      CycleCode.dead_cons dead1875 <|
      CycleCode.dead_cons dead1876 <|
      CycleCode.dead_cons dead1882 <|
      CycleCode.dead_cons dead1885 <|
      CycleCode.dead_cons dead1886 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
