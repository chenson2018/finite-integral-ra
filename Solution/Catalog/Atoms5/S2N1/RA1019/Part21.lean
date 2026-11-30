/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part14
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part19
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part20

/-!
# The refutation of $1019_{1316}$, part 21
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 21. -/
def lemmas21 : List CycleCode.ChunkLemma :=
  [⟨6, 0o111210010223300120214001220140024110300143340, 0, 1, 3, 3, [0o00003245106,
    0o10004325106, 0o20300006205, 0o30300006205], [0, 1, 2, 3, 2]⟩,
   ⟨6, 0o141430010122100310142001210210032320100412110, 0, 1, 4, 1, [0o41401560342,
    0o20300006532, 0o50505640213], [0, 1, 2]⟩,
   ⟨6, 0o421420030322100240132001210210032420300212140, 0, 1, 4, 3, [0o60101530264,
    0o70001532046, 0o100101325064, 0o110101523064, 0o120101325064, 0o130105341260], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨6, 0o113310010214200120142004110210043320100122110, 0, 1, 4, 1, [0o140300006315,
    0o150301246035, 0o160100243560], [0, 1, 2]⟩,
   ⟨6, 0o411420030224100120211001220110033110400211130, 0, 1, 4, 1, [0o161000132506,
    0o170501632504, 0o20000005416], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 21 are well formed and occur in no representation. -/
theorem dead21 : ∀ p ∈ lemmas21.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (5, 0), (0, 1), (0, 2), (1, 4), (5, 1), (3, 5), (3, 6), (3, 4), (3, 7), (3, 3),
       (5, 4), (0, 0), (5, 5), (4, 2), (5, 6)])
    (imports :=
      [(7, 0o221142020211420220133201110211011420340334140302221340),
       (7, 0o221332020211420220114201110214041120340433140302223340),
       (4, 0o441000030410000330100001110), (4, 0o443000030410000330100004110),
       (7, 0o411422030243110120431101330211034420110211110202111120),
       (7, 0o213144020434110130122104410112013210210312120303112140),
       (7, 0o343242040221340320213404220141021110120344310102331210),
       (7, 0o342324040212430320124302110121042210140233210303441340),
       (7, 0o423342030122340210111204210244042120410341330402323130),
       (7, 0o324342040122340210111203210244042120410341330402323130),
       (7, 0o423342030122440210111204210244042120410331330402323130),
       (7, 0o244142020431420330223103420243011220310334340302214140),
       (4, 0o411000030410000130400001130),
       (7, 0o231134020111140410322101140342011240210412320103312110),
       (6, 0o114310010211200120112003110210041120300122140),
       (7, 0o111343010224320120211201220112043110240341120104222310)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
