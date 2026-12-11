/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1925
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2090
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2129
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2532
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2533
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2533. -/
def lemmas2533 : List CycleCode.ChunkLemma :=
  [⟨8, 0o442111240343114430144312410133313410333114330441133340224133420, 0, 1, 4, 2,
    [0x01453480261, 0x11784756302, 0x20515802346, 0x30224503816], [0, 1, 2, 3, 3]⟩,
   ⟨8, 0o331434130123142310144441210344443430113314410334444130212443320, 0, 1, 3, 2,
    [0x10784673502, 0x21517802543, 0x31224705813], [0, 1, 2, 2]⟩]

/-- The networks of the lemmas of part 2533 are well formed and occur in no representation. -/
theorem dead2533 : ∀ p ∈ lemmas2533.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1925.map (fun l => (l.n, l.code)),
       lemmas2090.map (fun l => (l.n, l.code)),
       lemmas2129.map (fun l => (l.n, l.code)),
       lemmas2532.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 15), (3, 0), (2, 15), (0, 18)])
    (imports :=
      [(8, 0o314134430144444110144344410312214430332344130134432310144422310),
       (8, 0o421113240213144220331211130431313340431111340443421340324131430),
       (8, 0o322433130214413220421312140433444240331341330133133310413141340),
       (8, 0o344324130131334410141334310342431430333231430214332320114343110)])
    (CycleCode.dead_cons dead1925 <|
      CycleCode.dead_cons dead2090 <|
      CycleCode.dead_cons dead2129 <|
      CycleCode.dead_cons dead2532 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
