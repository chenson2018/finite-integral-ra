/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part507
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1112
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1368
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1516
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1909
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2005
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2083
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2093
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2104
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2114
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2119
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2126
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2168
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2247
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2429
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2500
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2506
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2509
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2509. -/
def lemmas2509 : List CycleCode.ChunkLemma :=
  [⟨8, 0o114434210413433140311414130243443120414341440334343130123144310, 0, 1, 3, 2,
    [0x01648265710, 0x10102517684, 0x21557821064, 0x30506845721, 0x40476284510, 0x51462583410,
    0x60262540813, 0x70421683540, 0x81275012846, 0x91452780146], [0, 1, 2, 3, 4, 5, 0, 2, 4, 6, 7,
    7, 8, 9]⟩,
   ⟨8, 0o314334230211441120334414130411431340132344110334441330121142310, 0, 1, 4, 2,
    [0xa1035107428, 0xb0217032845, 0xc1114753082, 0xd1025714038, 0xe1628763510, 0xf0204521873,
    0x100151042783, 0x111027514038, 0x120145732081, 0x70413786452], [0, 0, 1, 2, 1, 2, 1, 3, 4, 5,
    6, 7, 4, 8, 9]⟩,
   ⟨8, 0o413341240434312140333413330444134340131433410121144310422111240, 0, 1, 1, 1,
    [0x131542836517, 0x141352438617, 0x151784627351], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2509 are well formed and occur in no representation. -/
theorem dead2509 : ∀ p ∈ lemmas2509.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas507.map (fun l => (l.n, l.code)),
       lemmas1112.map (fun l => (l.n, l.code)),
       lemmas1368.map (fun l => (l.n, l.code)),
       lemmas1516.map (fun l => (l.n, l.code)),
       lemmas1909.map (fun l => (l.n, l.code)),
       lemmas2005.map (fun l => (l.n, l.code)),
       lemmas2083.map (fun l => (l.n, l.code)),
       lemmas2093.map (fun l => (l.n, l.code)),
       lemmas2104.map (fun l => (l.n, l.code)),
       lemmas2114.map (fun l => (l.n, l.code)),
       lemmas2119.map (fun l => (l.n, l.code)),
       lemmas2126.map (fun l => (l.n, l.code)),
       lemmas2168.map (fun l => (l.n, l.code)),
       lemmas2229.map (fun l => (l.n, l.code)),
       lemmas2247.map (fun l => (l.n, l.code)),
       lemmas2429.map (fun l => (l.n, l.code)),
       lemmas2500.map (fun l => (l.n, l.code)),
       lemmas2506.map (fun l => (l.n, l.code))])
    (refs :=
      [(14, 7), (13, 12), (7, 11), (8, 21), (15, 20), (6, 3), (2, 15), (17, 21), (16, 27),
       (12, 17), (10, 6), (9, 17), (10, 7), (11, 4), (0, 1), (8, 14), (11, 3), (4, 18), (1, 15),
       (5, 6), (17, 30), (3, 7)])
    (imports :=
      [(8, 0o131434310122124310314441230314442130131314110324244330134441210),
       (8, 0o311233430133414110414231340432323140124344310213122220144334110),
       (8, 0o131313410143213310124211410443333240144124410433123440143134310),
       (8, 0o334123130214143320142124110344314430114212410343414130313234430),
       (8, 0o131414210421433340141331210322341430334141230414332340123334110),
       (8, 0o332414430113344310314312130142443110213134420434432140144143310),
       (8, 0o441323340143134410314411430433233140314214330233343120134124310),
       (8, 0o342414330321431430234132220121341310124144210314311230431334140),
       (8, 0o123413110131343210144343310424441440233134220123434310113443210),
       (8, 0o113134310424433140223313220421214240134343210444331340133124410),
       (8, 0o442431240311431430131422110234341320342341330121344410121232210),
       (8, 0o413321440233141120234413320124333310114214210221444120341134230),
       (8, 0o133412410343321330142243410412343440221132120342222230141431410),
       (8, 0o344141430134141410332434330114214310331412130231444320141321310),
       (8, 0o443134440131323410441323340123111410442331240314233430143212110),
       (8, 0o413142240311144130444133140333111430243414320412413440324313130),
       (8, 0o413411340113423110432423140142443310331142430431242340133241310),
       (8, 0o434141440133243310341414330114213410334421130231444320143124310),
       (8, 0o344143130134144410332444330121314310333412230413441340214433120),
       (8, 0o323443430214413220222123120344444230313442430313114130143243110),
       (8, 0o444333140314413430344344130334434430213344320133134110113443310),
       (8, 0o243434120434343440433313340314144330411333140444434140313111430)])
    (CycleCode.dead_cons dead507 <|
      CycleCode.dead_cons dead1112 <|
      CycleCode.dead_cons dead1368 <|
      CycleCode.dead_cons dead1516 <|
      CycleCode.dead_cons dead1909 <|
      CycleCode.dead_cons dead2005 <|
      CycleCode.dead_cons dead2083 <|
      CycleCode.dead_cons dead2093 <|
      CycleCode.dead_cons dead2104 <|
      CycleCode.dead_cons dead2114 <|
      CycleCode.dead_cons dead2119 <|
      CycleCode.dead_cons dead2126 <|
      CycleCode.dead_cons dead2168 <|
      CycleCode.dead_cons dead2229 <|
      CycleCode.dead_cons dead2247 <|
      CycleCode.dead_cons dead2429 <|
      CycleCode.dead_cons dead2500 <|
      CycleCode.dead_cons dead2506 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
