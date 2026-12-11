/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Graphs

/-!
# A part of the census of far graphs on 6 vertices for $2997_{3013}$

The certificates of the extensions of the graphs 10 to 12 of the census on 5 vertices, for
each set of neighbours of a new vertex.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- A part of `pages6_1`. -/
def pages6_1_0 : Bank (List ℕ) :=
  .fork
      (.leaf [0x1d000004352102, 0x13000002045312, 0x13000002135402, 0x17000002543102,
      0x5000005432102, 0x6000005432102, 0x6000005342012, 0x7000005432102, 0x13000002345012, 0x5300,
      0x17000002504312, 0x5300, 0x6000005402132, 0x5300, 0x7000005042312, 0x5300, 0x13000002435102,
      0x17000002513402, 0x5410, 0x5410, 0x6000005312042, 0x7000005132402, 0x5410, 0x5410,
      0x17000002510432, 0x5300, 0x5410, 0x5300, 0x7000005102432, 0x5300, 0x5410, 0x5300])
      (.leaf [0x1f000004352102, 0x15000002015432, 0x15000002105432, 0x16000002105432,
      0xb000004351022, 0xc000000124352, 0xc000001024352, 0xe000005432102, 0x15000002345102, 0x5300,
      0x5310, 0x5300, 0xc000003421052, 0x5300, 0x5310, 0x5300, 0x15000002435102, 0x5400, 0x5410,
      0x5400, 0xc000004321052, 0x5400, 0x5410, 0x5400, 0x16000002435102, 0x5300, 0x5310, 0x5300,
      0xe000005102432, 0x5300, 0x5310, 0x5300])

/-- A part of `pages6_1`. -/
def pages6_1_1 : Bank (List ℕ) :=
  .fork pages6_1_0
      (.leaf [0x1e000004352102, 0x14000002015342, 0x17000002453102, 0x15000002013542,
      0x6000004531202, 0x7000000213542, 0xa000004532102, 0x8000005432102, 0x17000002015432, 0x5300,
      0x18000002543102, 0x5300, 0xa000000512342, 0x5300, 0x9000005432102, 0x5300, 0x14000002435102,
      0x5400, 0x5410, 0x5400, 0x7000004231502, 0x5400, 0x5410, 0x5400, 0x15000002431502, 0x5300,
      0x5410, 0x5300, 0x8000005012342, 0x5300, 0x5410, 0x5300])

/-- The certificates of the extensions of the graphs 10 to 12 on 5 vertices. -/
def pages6_1 : Bank (List ℕ) :=
  pages6_1_1

/-- The certificates of the extensions of the graphs 10 to 12 on 5 vertices are correct. -/
theorem pages6_1_ok : ∀ i, i < 3 →
    pageCheck graphs6 32 5 (graphs5.read (i + 10)) (pages6_1.read i) = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
