/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2079
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2192
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2577
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2587
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2592
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2594
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2595
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2595. -/
def lemmas2595 : List CycleCode.ChunkLemma :=
  [⟨8, 0o433241440312333330431443140133322310131431310421343340243431220, 0, 1, 3, 2,
    [0x00787412653, 0x10376318452, 0x20781702546, 0x31431587246, 0x41212764853, 0x20782501764,
    0x50162341785, 0x61072134658, 0x70668257134, 0x80010453278], [0, 1, 2, 3, 4, 5, 6, 2, 7, 5, 2,
    8, 9]⟩]

/-- The networks of the lemmas of part 2595 are well formed and occur in no representation. -/
theorem dead2595 : ∀ p ∈ lemmas2595.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1656.map (fun l => (l.n, l.code)),
       lemmas2079.map (fun l => (l.n, l.code)),
       lemmas2192.map (fun l => (l.n, l.code)),
       lemmas2577.map (fun l => (l.n, l.code)),
       lemmas2587.map (fun l => (l.n, l.code)),
       lemmas2590.map (fun l => (l.n, l.code)),
       lemmas2592.map (fun l => (l.n, l.code)),
       lemmas2594.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 2), (1, 0), (2, 9), (4, 12), (5, 0), (6, 0), (6, 1), (7, 0), (0, 5)])
    (imports :=
      [(8, 0o122114310314432230331412130434314340311141330324344130332131230),
       (8, 0o421333440231133220331311330234431320241311320433334440143141310),
       (8, 0o213212120124433110443343240243324420133143410432333340113433310),
       (8, 0o441211240321344430141341210122221410343131230441432440124423410),
       (8, 0o314423430344211130341424430114244410231221120313144330441221140),
       (8, 0o321342330134421210132231310331434330124442310432221240131344310),
       (8, 0o312434130314412130444322140124244410132344210424134340112222210),
       (8, 0o233432120211232320144133110343441430123324410332313230112343310),
       (8, 0o234341220341243330413324440313431130123423110421433240123243210)])
    (CycleCode.dead_cons dead1656 <|
      CycleCode.dead_cons dead2079 <|
      CycleCode.dead_cons dead2192 <|
      CycleCode.dead_cons dead2577 <|
      CycleCode.dead_cons dead2587 <|
      CycleCode.dead_cons dead2590 <|
      CycleCode.dead_cons dead2592 <|
      CycleCode.dead_cons dead2594 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
