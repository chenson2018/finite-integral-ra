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

namespace RACert.S6N0.C0.S9

open RACert RACert.Problem

theorem cover3513 : P.CoversSplit 26 10 3513 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3513 : P.leaf 36 3513 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3513) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3513) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3513 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3514 : P.CoversSplit 26 10 3514 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3514 : P.leaf 36 3514 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3514) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3514) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3514 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3515 : P.CoversSplit 26 10 3515 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3515 : P.leaf 36 3515 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3515) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3515) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3515 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3516 : P.CoversSplit 26 10 3516 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3516 : P.leaf 36 3516 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3516) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3516) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3516 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3517 : P.CoversSplit 26 10 3517 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3517 : P.leaf 36 3517 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3517) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3517) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3517 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3518 : P.CoversSplit 26 10 3518 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3518 : P.leaf 36 3518 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3518) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3518) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3518 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3519 : P.CoversSplit 26 10 3519 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3519 : P.leaf 36 3519 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3519) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3519) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3519 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3528 : P.CoversSplit 26 10 3528 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3528 : P.leaf 36 3528 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3528) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3528) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3528 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3529 : P.CoversSplit 26 10 3529 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3529 : P.leaf 36 3529 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3529) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3529) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3529 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3530 : P.CoversSplit 26 10 3530 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3530 : P.leaf 36 3530 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3530) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3530) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3530 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3531 : P.CoversSplit 26 10 3531 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3531 : P.leaf 36 3531 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3531) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3531) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3531 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3532 : P.CoversSplit 26 10 3532 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3532 : P.leaf 36 3532 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3532) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3532) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3532 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3533 : P.CoversSplit 26 10 3533 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3533 : P.leaf 36 3533 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3533) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3533) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3533 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3534 : P.CoversSplit 26 10 3534 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3534 : P.leaf 36 3534 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3534) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3534) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3534 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3535 : P.CoversSplit 26 10 3535 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3535 : P.leaf 36 3535 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3535) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3535) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3535 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3546 : P.CoversSplit 26 10 3546 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3546 : P.leaf 36 3546 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3546) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3546) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3546 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3547 : P.CoversSplit 26 10 3547 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3547 : P.leaf 36 3547 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3547) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3547) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3547 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3548 : P.CoversSplit 26 10 3548 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3548 : P.leaf 36 3548 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3548) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3548) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3548 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3549 : P.CoversSplit 26 10 3549 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3549 : P.leaf 36 3549 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3549) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3549) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3549 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3550 : P.CoversSplit 26 10 3550 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3550 : P.leaf 36 3550 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3550) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3550) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3550 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3551 : P.CoversSplit 26 10 3551 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3551 : P.leaf 36 3551 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3551) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3551) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3551 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3564 : P.CoversSplit 26 10 3564 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3564 : P.leaf 36 3564 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3564) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3564) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3564 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3565 : P.CoversSplit 26 10 3565 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3565 : P.leaf 36 3565 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3565) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3565) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3565 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3566 : P.CoversSplit 26 10 3566 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3566 : P.leaf 36 3566 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3566) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3566) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3566 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3567 : P.CoversSplit 26 10 3567 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3567 : P.leaf 36 3567 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3567) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3567) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3567 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3582 : P.CoversSplit 26 10 3582 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3582 : P.leaf 36 3582 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3582) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3582) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3582 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3583 : P.CoversSplit 26 10 3583 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h3583 : P.leaf 36 3583 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3583) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3583) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3583 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3840 : P.CoversSplit 26 10 3840 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [468]) (by decide +kernel)

theorem h3840 : P.leaf 36 3840 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3840) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3840) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3840 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3841 : P.CoversSplit 26 10 3841 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 489, 530, 538, 579, 608, 881, 922, 930, 979, 1658, 1665]) (by decide +kernel)

theorem h3841 : P.leaf 36 3841 = 64 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3841) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3841) (weight := fun _ => 1) (xs := [1023]) check rows elimOK (by decide) (by decide) cover3841 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3842 : P.CoversSplit 26 10 3842 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [468]) (by decide +kernel)

theorem h3842 : P.leaf 36 3842 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3842) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3842) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3842 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3843 : P.CoversSplit 26 10 3843 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [529]) (by decide +kernel)

theorem h3843 : P.leaf 36 3843 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3843) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3843) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3843 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover3846 : P.CoversSplit 26 10 3846 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [468]) (by decide +kernel)

theorem h3846 : P.leaf 36 3846 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 3846) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 3846) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover3846 (by decide) (by decide) (by decide +kernel)
  decide +kernel

def seg : List (ℕ × ℕ) := [(3513, 720), (3514, 720), (3515, 720), (3516, 720), (3517, 720), (3518, 720), (3519, 720), (3528, 360), (3529, 360), (3530, 720), (3531, 720), (3532, 720), (3533, 720), (3534, 720), (3535, 720), (3546, 360), (3547, 360), (3548, 720), (3549, 720), (3550, 720), (3551, 720), (3564, 360), (3565, 360), (3566, 720), (3567, 720), (3582, 360), (3583, 360), (3840, 45), (3841, 180), (3842, 360), (3843, 720), (3846, 180)]

theorem segOK : checkSeg 20 perms 3513 3847 seg = true :=
  checkSeg_of_cols colsOK (by decide +kernel)

theorem total : OrbitSeg 20 perms (P.leaf 36) 3513 3847 18045 11520 :=
  OrbitSeg.of_checkSum segOK (by decide +kernel) (W' := 11520)
    (SegSum.cons (w := 720) h3513 (SegSum.cons (w := 720) h3514 (SegSum.cons (w := 720) h3515 (SegSum.cons (w := 720) h3516 (SegSum.cons (w := 720) h3517 (SegSum.cons (w := 720) h3518 (SegSum.cons (w := 720) h3519 (SegSum.cons (w := 360) h3528 (SegSum.cons (w := 360) h3529 (SegSum.cons (w := 720) h3530 (SegSum.cons (w := 720) h3531 (SegSum.cons (w := 720) h3532 (SegSum.cons (w := 720) h3533 (SegSum.cons (w := 720) h3534 (SegSum.cons (w := 720) h3535 (SegSum.cons (w := 360) h3546 (SegSum.cons (w := 360) h3547 (SegSum.cons (w := 720) h3548 (SegSum.cons (w := 720) h3549 (SegSum.cons (w := 720) h3550 (SegSum.cons (w := 720) h3551 (SegSum.cons (w := 360) h3564 (SegSum.cons (w := 360) h3565 (SegSum.cons (w := 720) h3566 (SegSum.cons (w := 720) h3567 (SegSum.cons (w := 360) h3582 (SegSum.cons (w := 360) h3583 (SegSum.cons (w := 45) h3840 (SegSum.cons (w := 180) h3841 (SegSum.cons (w := 360) h3842 (SegSum.cons (w := 720) h3843 (SegSum.cons (w := 180) h3846 (show SegSum (P.leaf 36) [] 0 from rfl))))))))))))))))))))))))))))))))) (by decide)

end RACert.S6N0.C0.S9
