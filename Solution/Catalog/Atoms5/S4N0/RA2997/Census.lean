/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Graphs

/-!
# The census of far graphs for $2997_{3013}$

The census on `k` vertices (`census<k>`) for the small `k`, by the certificates `pages<k>` of
each graph on `k - 1` vertices and each set of neighbours of a new vertex. The larger levels are
in the modules `Census<k>`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The census on one vertex. -/
theorem census1 : Universal graphs1 1 1 :=
  Universal.grow universal_zero (fun _ _ => 2) (fun i hi => by
    obtain rfl : i = 0 := by omega
    decide +kernel)

/-- The certificates of the extensions of the graphs on 1 vertices. -/
def pages2 : Bank (List ℕ) :=
  (.leaf [0x102, 0x1000000000102])

/-- The certificates of the extensions of the graphs on 1 vertices are correct. -/
theorem pages2_ok : ∀ i, i < 1 →
    pageCheck graphs2 2 1 (graphs1.read (i + 0)) (pages2.read i) = true := by
  decide +kernel

/-- The census on 2 vertices. -/
theorem census2 : Universal graphs2 2 2 :=
  Universal.growPass census1 fun i hi => pass_of pages2 0 1 pages2_ok i (Nat.zero_le _) hi

/-- A part of `pages3`. -/
def pages3_0 : Bank (List ℕ) :=
  .fork (.leaf [0x2102, 0x1000000002102, 0x1000000002012, 0x2000000002102])
      (.leaf [0x1000000001202, 0x2000000000212, 0x2000000001202, 0x2100])

/-- The certificates of the extensions of the graphs on 2 vertices. -/
def pages3 : Bank (List ℕ) :=
  pages3_0

/-- The certificates of the extensions of the graphs on 2 vertices are correct. -/
theorem pages3_ok : ∀ i, i < 2 →
    pageCheck graphs3 3 2 (graphs2.read (i + 0)) (pages3.read i) = true := by
  decide +kernel

/-- The census on 3 vertices. -/
theorem census3 : Universal graphs3 3 3 :=
  Universal.growPass census2 fun i hi => pass_of pages3 0 2 pages3_ok i (Nat.zero_le _) hi

/-- A part of `pages4`. -/
def pages4_0 : Bank (List ℕ) :=
  .fork
      (.leaf [0x32102, 0x1000000032102, 0x1000000032012, 0x2000000032102, 0x1000000031022,
      0x2000000031202, 0x2000000030212, 0x3000000032102])
      (.leaf [0x2000000023102, 0x5000000023102, 0x5000000023012, 0x6000000032102, 0x3000000023102,
      0x3200, 0x3210, 0x3200])

/-- A part of `pages4`. -/
def pages4_1 : Bank (List ℕ) :=
  .fork pages4_0
      (.leaf [0x1000000023102, 0x2000000001322, 0x4000000032102, 0x5000000032102, 0x2000000021302,
      0x3200, 0x5000000030122, 0x3200])

/-- The certificates of the extensions of the graphs on 3 vertices. -/
def pages4 : Bank (List ℕ) :=
  pages4_1

/-- The certificates of the extensions of the graphs on 3 vertices are correct. -/
theorem pages4_ok : ∀ i, i < 3 →
    pageCheck graphs4 7 3 (graphs3.read (i + 0)) (pages4.read i) = true := by
  decide +kernel

/-- The census on 4 vertices. -/
theorem census4 : Universal graphs4 7 4 :=
  Universal.growPass census3 fun i hi => pass_of pages4 0 3 pages4_ok i (Nat.zero_le _) hi

/-- A part of `pages5`. -/
def pages5_0 : Bank (List ℕ) :=
  .fork
      (.leaf [0x6000000432102, 0x7000000432102, 0x7000000432012, 0x8000000432102, 0x7000000431022,
      0x8000000431202, 0x8000000430212, 0x9000000432102, 0x7000000421032, 0x8000000421302,
      0x8000000420312, 0x9000000423102, 0x8000000410322, 0x9000000413202, 0x9000000403212,
      0x321041])
      (.leaf [0xa000000324102, 0x34212, 0x124302, 0x4000000432102, 0x234012, 0x4200,
      0x4000000403212, 0x4200, 0x324102, 0x4000000412302, 0x4310, 0x4310, 0x4000000410322, 0x4200,
      0x4310, 0x4200])

/-- A part of `pages5`. -/
def pages5_1 : Bank (List ℕ) :=
  .fork
      (.leaf [0x8000000342102, 0xb000000342102, 0xb000000342012, 0xc000000432102, 0x341022,
      0x4000000021432, 0x4000000120432, 0x2000000432102, 0x9000000324102, 0x4300, 0x4310, 0x4300,
      0x1000000321042, 0x4300, 0x4310, 0x4300])
      (.leaf [0xc000000324102, 0x2000000014322, 0x2000000104322, 0x3000000104322, 0x2000000234102,
      0x4200, 0x4210, 0x4200, 0x2000000324102, 0x4300, 0x4310, 0x4300, 0x3000000324102, 0x4200,
      0x4210, 0x4200])

/-- A part of `pages5`. -/
def pages5_2 : Bank (List ℕ) :=
  .fork pages5_0 pages5_1

/-- A part of `pages5`. -/
def pages5_3 : Bank (List ℕ) :=
  .fork
      (.leaf [0x7000000342102, 0x8000000021432, 0xa000000432102, 0xb000000432102, 0xa000000431202,
      0xb000000431202, 0x432102, 0x1000000432102, 0x8000000321402, 0x4300, 0xb000000402132, 0x4300,
      0xb000000401232, 0x4300, 0x1000000402132, 0x4300])
      (.leaf [0xb000000324102, 0x1000000014232, 0x4000000342102, 0x2000000012432, 0x4000000014322,
      0x4200, 0x5000000432102, 0x4200, 0x1000000324102, 0x4300, 0x4310, 0x4300, 0x2000000321402,
      0x4200, 0x4310, 0x4200])

/-- A part of `pages5`. -/
def pages5_4 : Bank (List ℕ) :=
  .fork pages5_3
      (.leaf [0x9000000342102, 0x1000000342102, 0x1000000342012, 0x2000000342102, 0x1000000341022,
      0x2000000341202, 0x2000000340212, 0x3000000432102, 0x421031, 0x4300, 0x4310, 0x4300, 0x4320,
      0x4300, 0x4310, 0x4300])

/-- A part of `pages5`. -/
def pages5_5 : Bank (List ℕ) :=
  .fork pages5_2 pages5_4

/-- The certificates of the extensions of the graphs on 4 vertices. -/
def pages5 : Bank (List ℕ) :=
  pages5_5

/-- The certificates of the extensions of the graphs on 4 vertices are correct. -/
theorem pages5_ok : ∀ i, i < 7 →
    pageCheck graphs5 13 4 (graphs4.read (i + 0)) (pages5.read i) = true := by
  decide +kernel

/-- The census on 5 vertices. -/
theorem census5 : Universal graphs5 13 5 :=
  Universal.growPass census4 fun i hi => pass_of pages5 0 7 pages5_ok i (Nat.zero_le _) hi

end RACatalog.S4N0.RA2997
