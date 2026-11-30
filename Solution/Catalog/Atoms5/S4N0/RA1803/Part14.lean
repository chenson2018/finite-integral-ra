/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part9
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part11
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part12
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part13

/-!
# The refutation of $1803_{3013}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨7, 0o221143020422110240224201220144012210420414440103124210, 0, 1, 4, 3, [0o00100621375,
    0o10103021675, 0o20106532071, 0o30006532017], [0, 1, 2, 3]⟩,
   ⟨7, 0o132114010421140340132102210421011340140112210404411440, 0, 1, 3, 4, [0o20106351470,
    0o30006351407], [0, 1]⟩,
   ⟨7, 0o444121040114240410142404110322014430210222220401442140, 0, 1, 2, 4, [0o40105460273,
    0o50205406723, 0o60200004710, 0o60200005710, 0o60100002174, 0o70607650423, 0o100607360254],
    [0, 1, 2, 2, 2, 3, 4, 5, 6, 2]⟩,
   ⟨7, 0o424141040114340210142304110434014440410432340301434130, 0, 1, 3, 3, [0o41105320674,
    0o71607250364, 0o111100004170, 0o61200001752, 0o61200001732, 0o51205302764, 0o101607420653,
    0o120300007104], [0, 1, 2, 3, 4, 3, 5, 6, 7, 7, 2]⟩,
   ⟨7, 0o144441010244410420112304410124044110240442220201134420, 0, 1, 3, 3, [0o41103260574,
    0o51203206754, 0o71607630254, 0o101607460532, 0o130100005174, 0o140200005714, 0o120100004071],
    [0, 1, 2, 3, 4, 5, 6, 6]⟩,
   ⟨7, 0o114421010144210110243104420122044410440223240201112420, 0, 1, 2, 4, [0o150300357024,
    0o160500765023, 0o160500756023, 0o50106532074, 0o170400472365, 0o160300027354, 0o60300007021],
    [0, 1, 2, 3, 4, 1, 2, 5, 6, 6, 6, 6, 6]⟩,
   ⟨7, 0o414441040411220140432104140124041310240422220201214420, 0, 1, 2, 3, [0o200607264305,
    0o160200035764, 0o211607035624, 0o220607560423, 0o110300007150], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 2), (6, 3), (7, 2), (7, 1), (7, 3), (4, 5), (0, 0), (4, 4), (7, 4), (1, 0), (1, 2),
       (1, 3), (1, 4), (5, 0), (3, 0), (8, 0), (2, 31), (2, 1), (7, 8)])
    (imports :=
      [(7, 0o321441030141120210411201440431041140120411310201221220),
       (7, 0o414112040213410120411204140431013140120141310302121230),
       (7, 0o211334020221210120143401210244031420410323440304144130),
       (7, 0o211344020221120120144301210244031420140414410304234430),
       (7, 0o144411010444110440112404410122044110230112220101142310),
       (7, 0o144141010441410440121204410414011240210441120301124130),
       (4, 0o224000020420000240400004240),
       (7, 0o212141020414140140414102140412014140410414140301412130),
       (7, 0o142411010423110440114402210144043110440114440101144410),
       (4, 0o322000030220000220200002220), (4, 0o332000030320000330300002230),
       (4, 0o432000040320000330200002220), (4, 0o442000040320000430200002220),
       (6, 0o412120040214100120213002120410014140400213140),
       (6, 0o422110040114400210144002110420014440100144210),
       (6, 0o442110040112200410144002110440012440100124410),
       (7, 0o132121010431410340141402310414011440410241140201144120),
       (7, 0o311212030431410140141401310414021440410141140202144120),
       (7, 0o142311010424110440114402210144034110340114430101144410)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
