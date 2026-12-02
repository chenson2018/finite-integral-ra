/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part13
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part17
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part19

/-!
# The refutation of $758_{1316}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨6, 0o311410040213400120431001130410034430100131110, 0, 1, 2, 2, [0o00100351264,
    0o11200241653, 0o20103104562], [0, 1, 2]⟩,
   ⟨6, 0o431110030124300410431001230410013430400141130, 0, 1, 2, 2, [0o31200231654,
    0o41300016345, 0o50100521463], [0, 1, 2]⟩,
   ⟨6, 0o344420040313400340123003110310034240300234140, 0, 1, 2, 2, [0o61200350624,
    0o71200435602, 0o100500614302, 0o110400160342], [0, 1, 2, 3, 3]⟩,
   ⟨6, 0o344340040412300330431003130410042430300341140, 0, 1, 2, 2, [0o120300536042,
    0o50200204615], [0, 1]⟩,
   ⟨6, 0o143230010324100340134004210430023430300413440, 0, 1, 2, 2, [0o131606421503,
    0o140200230645, 0o50200405613], [0, 1, 2]⟩,
   ⟨6, 0o311210040124300110431001230410023430400141130, 0, 1, 2, 2, [0o151303406521,
    0o160405463102, 0o170305416302], [0, 1, 2]⟩,
   ⟨6, 0o424310030243400220432003330410044430100132110, 0, 1, 2, 2, [0o200300256031,
    0o210302106354], [0, 1]⟩,
   ⟨6, 0o334340040412300430431003130410042430300341140, 0, 1, 2, 2, [0o220300536042,
    0o50200204615], [0, 1]⟩,
   ⟨6, 0o431110030124300410431001230410013430100141110, 0, 1, 2, 2, [0o31200231654,
    0o231000132456, 0o50100521463], [0, 1, 2]⟩,
   ⟨6, 0o421340030241300220431001330410041430300341140, 0, 1, 2, 2, [0o240200012645,
    0o250004315026], [0, 1]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 3), (2, 39), (9, 0), (0, 13), (0, 66), (8, 3), (2, 13), (6, 5), (6, 4), (2, 44),
       (0, 109), (3, 38), (2, 57), (7, 4), (5, 7), (9, 1), (4, 4), (9, 2), (1, 10), (2, 9),
       (8, 6), (9, 4)])
    (imports :=
      [(7, 0o111123010134320110412301430324013140410242230104243110),
       (6, 0o133140010413200430243004120430014330100324410),
       (7, 0o312134040143230110312102340421014130210422220303411140),
       (6, 0o433120030443100430214004320310014140300213140),
       (6, 0o421310030234100220314001440130043110400113430),
       (6, 0o114430010424300130324003240210033220400443130),
       (6, 0o441130030213400320214001120310014140100433110),
       (6, 0o431310030414100430323001140230043220100114410),
       (6, 0o221240020423400230341001240310024340100331110),
       (6, 0o232440020241400420431002330410031430100331110),
       (6, 0o414340030313400140213003120410044130100334110),
       (7, 0o212321020231140120334102440243041420430213330401314430),
       (6, 0o131240010414300430214001120310023140100343110),
       (7, 0o114134010413230130211403120342014140120421310303432240),
       (7, 0o341211040114320310422301130314023240430142130101243410),
       (7, 0o323111040421320230244304220423011330140143210101244310),
       (6, 0o321340040212300220212001120210042120300342140),
       (7, 0o414333030124440110221303220441043230220431320404341230),
       (6, 0o314340040313400140213003120410044130100334110),
       (6, 0o344120040313400340213003120410014130300234140),
       (6, 0o412430030321400140431002230410031430300431140),
       (7, 0o213343020321430140433204230412041430120334110404422230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
