/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part325
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part525
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part530
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part694
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part704
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part722
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part905
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part988
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1184
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1265
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1270
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1312
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1423
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1574
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1716
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1784
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1791
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1852
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1922
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1923
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1941
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2142
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2146
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2151
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2179
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2182
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2200
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2289
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2290
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2291
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2293
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2293. -/
def lemmas2293 : List CycleCode.ChunkLemma :=
  [⟨8, 0o433134140443132340134123410123113310412314240324313130112212210, 0, 1, 3, 4,
    [0x00325168703, 0x10474382651, 0x21783526701, 0x30154031786, 0x40276235810, 0x51362438751,
    0x61030275168, 0x71174351086, 0x81200062831], [0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 8]⟩,
   ⟨8, 0o234132420321112330144214210341311430324314430212121220142134110, 0, 1, 3, 4,
    [0x60051742038, 0x20785273410, 0x01372038415, 0x41243752801, 0x90447082653, 0xa0784657302,
    0xb0307248563, 0xc1554837602], [0, 1, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨8, 0o431413240123341310434121240122243310412134240323412130121222210, 0, 1, 3, 4,
    [0x00323178605, 0x21785327601, 0x40267253810, 0xa1786452713, 0xb1312368547, 0x61050263178,
    0x91462183457], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o413413240433112140432323340121243310141112210333131430122221310, 0, 1, 3, 4,
    [0x21784657301, 0xd0782453716, 0x00356178304, 0x40237546810], [0, 1, 2, 3]⟩,
   ⟨8, 0o412342140413321140443132140214433420124433110242214220111344410, 0, 1, 3, 4,
    [0xe1554862307, 0x20787632510, 0xf1165230481, 0x01336028517, 0x41252376801], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o314122130131334110344334330414111440334234130442334340114314410, 0, 1, 3, 4,
    [0x81300058610, 0x100200652801, 0x111500842056, 0x81300028463, 0x121658732416,
    0x130321638540], [0, 0, 1, 2, 3, 4, 5, 3, 3, 0, 0, 1]⟩,
   ⟨8, 0o432334440313433330121142110134433210144341310434314440143444310, 0, 1, 4, 3,
    [0x141162401387, 0x150373428601, 0x161427580164, 0x170006342178, 0x80300038210,
    0x180782673401, 0x100100250187], [0, 1, 1, 2, 3, 4, 4, 4, 4, 4, 5, 5, 6]⟩,
   ⟨8, 0o443113340343134430412133440324113130241112220413314440434311140, 0, 1, 1, 3,
    [0x191256731804, 0x1a0017542368, 0x1b0317568304, 0x1c0618567304], [0, 1, 2, 3]⟩,
   ⟨8, 0o341413130314343430111441110434444140433131340343444330113443410, 0, 1, 2, 4,
    [0x1d0572854306, 0x1e0781230645, 0x1f0313508264, 0x200782345610, 0x211524815360,
    0x220232645810], [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o423413140443312240144343410334243430142134310333134430112422310, 0, 1, 4, 4,
    [0x231540856123, 0x80400083761, 0x111500823716, 0x241608154632, 0x250300138745,
    0x261517863024, 0x80400083561, 0x271561820345, 0x280783160524, 0x291302358601, 0x2a0346218350,
    0x100300728361], [0, 0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 1, 2, 8, 9, 10, 10, 1, 11]⟩]

/-- The networks of the lemmas of part 2293 are well formed and occur in no representation. -/
theorem dead2293 : ∀ p ∈ lemmas2293.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas325.map (fun l => (l.n, l.code)),
       lemmas424.map (fun l => (l.n, l.code)),
       lemmas525.map (fun l => (l.n, l.code)),
       lemmas530.map (fun l => (l.n, l.code)),
       lemmas694.map (fun l => (l.n, l.code)),
       lemmas704.map (fun l => (l.n, l.code)),
       lemmas722.map (fun l => (l.n, l.code)),
       lemmas905.map (fun l => (l.n, l.code)),
       lemmas988.map (fun l => (l.n, l.code)),
       lemmas1184.map (fun l => (l.n, l.code)),
       lemmas1265.map (fun l => (l.n, l.code)),
       lemmas1270.map (fun l => (l.n, l.code)),
       lemmas1312.map (fun l => (l.n, l.code)),
       lemmas1414.map (fun l => (l.n, l.code)),
       lemmas1423.map (fun l => (l.n, l.code)),
       lemmas1574.map (fun l => (l.n, l.code)),
       lemmas1716.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1784.map (fun l => (l.n, l.code)),
       lemmas1791.map (fun l => (l.n, l.code)),
       lemmas1852.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1922.map (fun l => (l.n, l.code)),
       lemmas1923.map (fun l => (l.n, l.code)),
       lemmas1941.map (fun l => (l.n, l.code)),
       lemmas1963.map (fun l => (l.n, l.code)),
       lemmas2142.map (fun l => (l.n, l.code)),
       lemmas2146.map (fun l => (l.n, l.code)),
       lemmas2151.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2179.map (fun l => (l.n, l.code)),
       lemmas2182.map (fun l => (l.n, l.code)),
       lemmas2200.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2289.map (fun l => (l.n, l.code)),
       lemmas2290.map (fun l => (l.n, l.code)),
       lemmas2291.map (fun l => (l.n, l.code))])
    (refs :=
      [(34, 1), (22, 31), (26, 29), (4, 0), (28, 5), (23, 0), (19, 13), (4, 24), (21, 5),
       (27, 22), (1, 26), (5, 22), (7, 14), (24, 18), (13, 3), (10, 0), (29, 0), (33, 22),
       (35, 26), (16, 22), (35, 27), (2, 19), (14, 11), (15, 29), (3, 18), (32, 23), (35, 30),
       (20, 6), (31, 31), (8, 22), (20, 7), (11, 27), (11, 28), (18, 2), (36, 1), (9, 28),
       (25, 17), (12, 31), (35, 0), (0, 25), (30, 27), (17, 22), (6, 16)])
    (imports :=
      [(8, 0o431132440141323310344111430342311430331334430112212310243131120),
       (8, 0o311343430112413110243311120133432410143443310433133440143143310),
       (8, 0o211414320434121140334211330142444310324114430134222210131144310),
       (8, 0o123133410113334210211323120112313110443331140143332410344233430),
       (8, 0o431334140134332310441321340321234430112331210434331140112222310),
       (8, 0o134433410231434320134144310214141320143344110433314440144413310),
       (8, 0o231414120212124320434141140433242340131114310434213340114421310),
       (8, 0o414312340114143110412144140124334110134112210422414340133434210),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o432421340443231340312142430421143140143222210311311430431413140),
       (8, 0o112143410214334120321212130341414230143431410433321440144143310),
       (8, 0o413312440341321130444133440112331410224134120342212230141334410),
       (8, 0o123441310143243210314433430113443110234424120211443320133344110),
       (8, 0o421134340221131220413131240313411130443313140344313430131343410),
       (8, 0o313434130111232110331423130441341340133321410344341330112233410),
       (8, 0o344113230434311440131324310321214330341131230433131440321221330),
       (6, 0o134430010413300340144004110340043430100334410),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o313344130141431110123243410434131240134443310344324330411414440),
       (8, 0o433141440334341330111343310344414130433431440331434330141443310),
       (8, 0o314443330443114140331124430133343310343411330443113440134233410),
       (8, 0o323144430113344210331443130143413310143431410334443430144443310),
       (8, 0o411433440413332140431411140343443330143331410433343440142143310),
       (8, 0o344314430314344430114334110342134130433134440434432340144313310),
       (8, 0o411334340431334140431331340324431330144331210444334440134344410),
       (8, 0o431114340344133330141441410331414430433111340134341310133443310),
       (8, 0o314443330431144140421314340234441220214411320343434130134144410),
       (8, 0o313344430441133140321343430134431210414411340134334110143444310),
       (8, 0o313344430214414120341343130434434440133441310134134310144443310),
       (8, 0o144141310113443410211234120114313110441441140341424430333331430),
       (8, 0o411212240331444130443311340344121430344143430132434410124114310),
       (8, 0o341434430131444410421311340243441220132341410334433330144142310),
       (8, 0o131234210431334340414331340114421110344334130434334440124344310),
       (8, 0o434134340131313310321424330343111230143331410344143430433213440),
       (8, 0o444133340331434430133434310114411310244343120423344440134344210),
       (8, 0o211334420332142130413411340343332130144313410434443440142134310),
       (8, 0o313222430312114130431343140133322310344211330442133440144434410),
       (7, 0o124124010443430240143404410321013430320243230104341210),
       (8, 0o431314340133114310213421320424333140214113220424144140434234240),
       (8, 0o114243310341334130431244440414321340223431120433324240134433310),
       (8, 0o241413220432413440113341310243442120432143440413133340323442130),
       (7, 0o134444010324230330133404210233044320210423320104343110),
       (8, 0o434131240311342330341434130443111440134331410421443340422314240)])
    (CycleCode.dead_cons dead325 <|
      CycleCode.dead_cons dead424 <|
      CycleCode.dead_cons dead525 <|
      CycleCode.dead_cons dead530 <|
      CycleCode.dead_cons dead694 <|
      CycleCode.dead_cons dead704 <|
      CycleCode.dead_cons dead722 <|
      CycleCode.dead_cons dead905 <|
      CycleCode.dead_cons dead988 <|
      CycleCode.dead_cons dead1184 <|
      CycleCode.dead_cons dead1265 <|
      CycleCode.dead_cons dead1270 <|
      CycleCode.dead_cons dead1312 <|
      CycleCode.dead_cons dead1414 <|
      CycleCode.dead_cons dead1423 <|
      CycleCode.dead_cons dead1574 <|
      CycleCode.dead_cons dead1716 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1784 <|
      CycleCode.dead_cons dead1791 <|
      CycleCode.dead_cons dead1852 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1922 <|
      CycleCode.dead_cons dead1923 <|
      CycleCode.dead_cons dead1941 <|
      CycleCode.dead_cons dead1963 <|
      CycleCode.dead_cons dead2142 <|
      CycleCode.dead_cons dead2146 <|
      CycleCode.dead_cons dead2151 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2179 <|
      CycleCode.dead_cons dead2182 <|
      CycleCode.dead_cons dead2200 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2289 <|
      CycleCode.dead_cons dead2290 <|
      CycleCode.dead_cons dead2291 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
