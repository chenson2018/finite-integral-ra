/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Counts.Atoms7.S6N0.C0.Actions

/-! Generated identity-class certificate for the product-row count. -/

set_option linter.style.longLine false
set_option maxRecDepth 100000
set_option Elab.async false

@[expose] public section

namespace RACert.S6N0.C0.S27

open RACert RACert.Problem

theorem cover14065 : P.CoversSplit 26 10 14065 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [475]) (by decide +kernel)

theorem h14065 : P.leaf 36 14065 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14065) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14065) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14065 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14066 : P.CoversSplit 26 10 14066 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14066 : P.leaf 36 14066 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14066) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14066) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14066 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14067 : P.CoversSplit 26 10 14067 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14067 : P.leaf 36 14067 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14067) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14067) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14067 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14068 : P.CoversSplit 26 10 14068 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [475]) (by decide +kernel)

theorem h14068 : P.leaf 36 14068 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14068) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14068) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14068 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14069 : P.CoversSplit 26 10 14069 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [475]) (by decide +kernel)

theorem h14069 : P.leaf 36 14069 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14069) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14069) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14069 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14070 : P.CoversSplit 26 10 14070 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14070 : P.leaf 36 14070 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14070) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14070) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14070 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14071 : P.CoversSplit 26 10 14071 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14071 : P.leaf 36 14071 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14071) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14071) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14071 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14072 : P.CoversSplit 26 10 14072 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14072 : P.leaf 36 14072 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14072) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14072) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14072 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14073 : P.CoversSplit 26 10 14073 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14073 : P.leaf 36 14073 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14073) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14073) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14073 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14074 : P.CoversSplit 26 10 14074 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14074 : P.leaf 36 14074 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14074) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14074) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14074 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14075 : P.CoversSplit 26 10 14075 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14075 : P.leaf 36 14075 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14075) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14075) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14075 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14076 : P.CoversSplit 26 10 14076 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14076 : P.leaf 36 14076 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14076) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14076) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14076 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14077 : P.CoversSplit 26 10 14077 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14077 : P.leaf 36 14077 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14077) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14077) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14077 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14078 : P.CoversSplit 26 10 14078 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14078 : P.leaf 36 14078 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14078) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14078) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14078 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14079 : P.CoversSplit 26 10 14079 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h14079 : P.leaf 36 14079 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14079) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14079) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14079 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14112 : P.CoversSplit 26 10 14112 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h14112 : P.leaf 36 14112 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14112) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14112) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14112 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14113 : P.CoversSplit 26 10 14113 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h14113 : P.leaf 36 14113 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14113) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14113) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14113 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14115 : P.CoversSplit 26 10 14115 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h14115 : P.leaf 36 14115 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14115) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14115) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14115 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14117 : P.CoversSplit 26 10 14117 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h14117 : P.leaf 36 14117 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14117) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14117) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14117 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14119 : P.CoversSplit 26 10 14119 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h14119 : P.leaf 36 14119 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14119) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14119) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14119 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14127 : P.CoversSplit 26 10 14127 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h14127 : P.leaf 36 14127 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14127) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14127) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14127 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14128 : P.CoversSplit 26 10 14128 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [538, 579, 873, 930, 972, 979, 1265, 1273, 1315, 1665]) (by decide +kernel)

theorem h14128 : P.leaf 36 14128 = 256 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14128) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14128) (weight := fun _ => 1) (xs := [1023]) check rows elimOK (by decide) (by decide) cover14128 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14129 : P.CoversSplit 26 10 14129 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 489, 538, 579, 873, 930, 972, 979, 1265, 1273, 1315, 1665]) (by decide +kernel)

theorem h14129 : P.leaf 36 14129 = 16576 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14129) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14129) (weight := fun _ => 1) (xs := [1023]) check rows elimOK (by decide) (by decide) cover14129 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover14131 : P.CoversSplit 26 10 14131 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 489, 538, 579, 873, 930, 972, 979, 1315, 1665]) (by decide +kernel)

theorem h14131 : P.leaf 36 14131 = 191744 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14131) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14131) (weight := fun _ => 1) (xs := [1023]) check rows elimOK (by decide) (by decide) cover14131 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover15154 : P.CoversSplit 26 10 15154 0x8000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 489, 538, 579, 930, 972, 979, 1315, 1322, 1658, 1665]) (by decide +kernel)

theorem h15154 : P.leaf 36 15154 = 8608 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 15154) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 15154) (weight := fun _ => 1) (xs := [1007, 1023]) check rows elimOK (by decide) (by decide) cover15154 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem h14132 : P.leaf 36 14132 = 8608 :=
  orient4 (v := 15154) (by decide) (by decide +kernel) h15154

theorem cover15155 : P.CoversSplit 26 10 15155 0x8000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 489, 538, 579, 930, 972, 979, 1315, 1658, 1665]) (by decide +kernel)

theorem h15155 : P.leaf 36 15155 = 221312 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 15155) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 15155) (weight := fun _ => 1) (xs := [1007, 1023]) check rows elimOK (by decide) (by decide) cover15155 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem h14133 : P.leaf 36 14133 = 221312 :=
  orient4 (v := 15155) (by decide) (by decide +kernel) h15155

theorem cover36323 : P.CoversSplit 26 10 36323 0x8000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 489, 608, 629, 636, 881, 922, 930, 965]) (by decide +kernel)

theorem h36323 : P.leaf 36 36323 = 219200 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 36323) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 36323) (weight := fun _ => 1) (xs := [1007, 1023]) check rows elimOK (by decide) (by decide) cover36323 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem h14134 : P.leaf 36 14134 = 219200 :=
  orient72 (v := 36323) (by decide) (by decide +kernel) h36323

theorem cover14135 : P.CoversSplit 26 10 14135 0xcc00040000000000000000000000000000000000000000000000000000000000440000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [489, 538, 579, 930, 972, 979, 1265, 1658, 1665]) (by decide +kernel)

theorem h14135 : P.leaf 36 14135 = 1619328 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14135) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14135) (weight := fun _ => 1) (xs := [698, 762, 766, 1002, 1018, 1019, 1022, 1023]) check rows elimOK (by decide) (by decide) cover14135 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover45875 : P.CoversSplit 26 10 45875 0x8000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 489, 538, 579, 873, 930, 1315, 1665]) (by decide +kernel)

theorem h45875 : P.leaf 36 45875 = 337616 := by
  apply leaf_weighted (k := 26) (d := 10) (H := 45875) (keep := keep2) (twice := twice2) rows (by decide) (by decide) bal2 (invRow2 (H := 45875) (by decide) (by decide +kernel))
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 45875) (weight := rowWeight keep2 twice2) (xs := [255, 511, 767, 1023]) check rows elimOK (by decide) (by decide) cover45875 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem h14140 : P.leaf 36 14140 = 337616 :=
  orient80 (v := 45875) (by decide) (by decide +kernel) h45875

theorem cover36331 : P.CoversSplit 26 10 36331 0xa0a0a0a000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200020002000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 629, 636, 922, 930, 965, 1265, 1322]) (by decide +kernel)

theorem h36331 : P.leaf 36 36331 = 1625248 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 36331) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 36331) (weight := fun _ => 1) (xs := [453, 469, 485, 501, 965, 997, 999, 1005, 1007, 1013, 1015, 1021, 1023]) check rows elimOK (by decide) (by decide) cover36331 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem h14141 : P.leaf 36 14141 = 1625248 :=
  orient6 (v := 36331) (by decide) (by decide +kernel) h36331

theorem cover14143 : P.CoversSplit 26 10 14143 0xffff050000000000000000000000000000300000000000000000000000000000555500000000000005050000000000000010000000000000000000000000000033330100003300000000000000000000000000000000000000000000000000001111000000110000010100000001000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [538, 579, 972, 979, 1265, 1273, 1322, 1658]) (by decide +kernel)

noncomputable def f14143 (i : ℕ) := rowWeight keep2 twice2 i * P.leaf 26 (14482432 + i)

theorem c14143_0 : rowSum f14143 0 1024 = 8069388 := by
  apply weightedChunk_eq (b := 20) (m := 6) (d := 10) (H := 14143) (keep := keep2) (twice := twice2) check rows elimOK (by decide) (by decide) cover14143 (by decide)
  decide +kernel

theorem sum14143 : rowSum f14143 0 1024 = 8069388 :=
  c14143_0

theorem h14143 : P.leaf 36 14143 = 8069388 :=
  leaf_weighted (k := 26) (d := 10) (H := 14143) (keep := keep2) (twice := twice2) rows (by decide) (by decide) (bal2) (invRow2 (H := 14143) (by decide) (by decide +kernel)) sum14143

theorem cover14176 : P.CoversSplit 26 10 14176 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h14176 : P.leaf 36 14176 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 14176) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 14176) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover14176 (by decide) (by decide) (by decide +kernel)
  decide +kernel

def seg : List (ℕ × ℕ) := [(14065, 360), (14066, 720), (14067, 720), (14068, 720), (14069, 720), (14070, 720), (14071, 720), (14072, 720), (14073, 720), (14074, 720), (14075, 720), (14076, 720), (14077, 720), (14078, 720), (14079, 720), (14112, 180), (14113, 720), (14115, 360), (14117, 720), (14119, 720), (14127, 180), (14128, 360), (14129, 720), (14131, 360), (14132, 720), (14133, 720), (14134, 720), (14135, 720), (14140, 360), (14141, 720), (14143, 360), (14176, 720)]

theorem segOK : checkSeg 20 perms 14065 14177 seg = true :=
  checkSeg_of_cols colsOK (by decide +kernel)

theorem total : OrbitSeg 20 perms (P.leaf 36) 14065 14177 19800 5767037280 :=
  OrbitSeg.of_checkSum segOK (by decide +kernel) (W' := 5767037280)
    (SegSum.cons (w := 360) h14065 (SegSum.cons (w := 720) h14066 (SegSum.cons (w := 720) h14067 (SegSum.cons (w := 720) h14068 (SegSum.cons (w := 720) h14069 (SegSum.cons (w := 720) h14070 (SegSum.cons (w := 720) h14071 (SegSum.cons (w := 720) h14072 (SegSum.cons (w := 720) h14073 (SegSum.cons (w := 720) h14074 (SegSum.cons (w := 720) h14075 (SegSum.cons (w := 720) h14076 (SegSum.cons (w := 720) h14077 (SegSum.cons (w := 720) h14078 (SegSum.cons (w := 720) h14079 (SegSum.cons (w := 180) h14112 (SegSum.cons (w := 720) h14113 (SegSum.cons (w := 360) h14115 (SegSum.cons (w := 720) h14117 (SegSum.cons (w := 720) h14119 (SegSum.cons (w := 180) h14127 (SegSum.cons (w := 360) h14128 (SegSum.cons (w := 720) h14129 (SegSum.cons (w := 360) h14131 (SegSum.cons (w := 720) h14132 (SegSum.cons (w := 720) h14133 (SegSum.cons (w := 720) h14134 (SegSum.cons (w := 720) h14135 (SegSum.cons (w := 360) h14140 (SegSum.cons (w := 720) h14141 (SegSum.cons (w := 360) h14143 (SegSum.cons (w := 720) h14176 (show SegSum (P.leaf 36) [] 0 from rfl))))))))))))))))))))))))))))))))) (by decide)

end RACert.S6N0.C0.S27
