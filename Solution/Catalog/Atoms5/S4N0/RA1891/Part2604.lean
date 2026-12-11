/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part495
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2002
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2210
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2221
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2242
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2592
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2603
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2604
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2604. -/
def lemmas2604 : List CycleCode.ChunkLemma :=
  [⟨8, 0o423112440434113240331443330443414340233111420322143330143443210, 0, 1, 3, 4,
    [0x00200034810, 0x11432085741, 0x21305108234], [0, 0, 1, 1, 2]⟩,
   ⟨8, 0o311444130314344130234331120143244310112434410344433130114322410, 0, 1, 3, 4,
    [0x00200052810, 0x31786041572, 0x41100031285, 0x21306108452, 0x50264150872, 0x01100012386],
    [0, 0, 1, 2, 3, 3, 4, 3, 5]⟩,
   ⟨8, 0o413144340343133130324413430144413210142414410334344430133142310, 0, 1, 4, 3,
    [0x60402387401, 0x40100001584, 0x00200027801, 0x70503874601, 0x81100016284], [0, 1, 1, 2, 3,
    4]⟩,
   ⟨7, 0o433144040143320310413303440434013140430433340104234310, 0, 1, 4, 2, [0x90126410573,
    0xa0637026145, 0xb1550716234, 0xc0462173450, 0xd0403472516, 0xe0153104276, 0xf1410572634], [0,
    1, 2, 3, 4, 5, 6]⟩]

/-- The networks of the lemmas of part 2604 are well formed and occur in no representation. -/
theorem dead2604 : ∀ p ∈ lemmas2604.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas495.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1588.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2002.map (fun l => (l.n, l.code)),
       lemmas2210.map (fun l => (l.n, l.code)),
       lemmas2221.map (fun l => (l.n, l.code)),
       lemmas2226.map (fun l => (l.n, l.code)),
       lemmas2242.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2592.map (fun l => (l.n, l.code)),
       lemmas2603.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 6), (0, 28), (11, 0), (2, 24), (3, 5), (7, 14), (11, 3), (10, 8), (1, 16), (10, 12),
       (5, 1), (11, 1), (6, 4), (4, 10), (8, 27), (11, 2)])
    (imports :=
      [(5, 0o413300040134000110430003340100034310),
       (8, 0o241413420241134420433311440134341310243113320423334440444133240),
       (7, 0o331144030134440310424301340413014240230444120304433330),
       (8, 0o144314410313444430214134120421333140434144240134411310344334330),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o143433310322314430314433230311442130314334130243141120434344440),
       (7, 0o114433010411240140314304130334041130440324340103434410),
       (7, 0o411324040311430130343401130444031440330243430104344310),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o114331410344423130331344430132334310244341320141232410143434410),
       (8, 0o144334410412232440341324130141332410434321440334331330142234310),
       (8, 0o214343120313434130221444120334433230144441310313344430314444130),
       (8, 0o141334410444133440233311420131434310444313340134331410243144320),
       (8, 0o434321440414433340311334130412234140341241130341332430443321440),
       (8, 0o432131440344433330134242410334414330133344310411324340143443110),
       (8, 0o142334410234334420143312310324434430131333210444334340344141430)])
    (CycleCode.dead_cons dead495 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1588 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2002 <|
      CycleCode.dead_cons dead2210 <|
      CycleCode.dead_cons dead2221 <|
      CycleCode.dead_cons dead2226 <|
      CycleCode.dead_cons dead2242 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2592 <|
      CycleCode.dead_cons dead2603 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
