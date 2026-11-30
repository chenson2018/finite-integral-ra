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

namespace RACert.S6N0.C0.S24

open RACert RACert.Problem

theorem cover13687 : P.CoversSplit 26 10 13687 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13687 : P.leaf 36 13687 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13687) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13687) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13687 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13688 : P.CoversSplit 26 10 13688 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13688 : P.leaf 36 13688 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13688) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13688) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13688 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13689 : P.CoversSplit 26 10 13689 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13689 : P.leaf 36 13689 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13689) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13689) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13689 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13690 : P.CoversSplit 26 10 13690 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13690 : P.leaf 36 13690 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13690) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13690) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13690 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13691 : P.CoversSplit 26 10 13691 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13691 : P.leaf 36 13691 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13691) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13691) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13691 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13692 : P.CoversSplit 26 10 13692 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13692 : P.leaf 36 13692 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13692) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13692) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13692 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13693 : P.CoversSplit 26 10 13693 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13693 : P.leaf 36 13693 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13693) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13693) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13693 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13694 : P.CoversSplit 26 10 13694 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13694 : P.leaf 36 13694 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13694) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13694) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13694 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13695 : P.CoversSplit 26 10 13695 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13695 : P.leaf 36 13695 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13695) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13695) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13695 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13792 : P.CoversSplit 26 10 13792 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [482]) (by decide +kernel)

theorem h13792 : P.leaf 36 13792 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13792) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13792) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13792 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13793 : P.CoversSplit 26 10 13793 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [482]) (by decide +kernel)

theorem h13793 : P.leaf 36 13793 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13793) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13793) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13793 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13795 : P.CoversSplit 26 10 13795 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [482]) (by decide +kernel)

theorem h13795 : P.leaf 36 13795 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13795) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13795) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13795 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13796 : P.CoversSplit 26 10 13796 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13796 : P.leaf 36 13796 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13796) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13796) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13796 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13797 : P.CoversSplit 26 10 13797 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13797 : P.leaf 36 13797 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13797) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13797) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13797 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13798 : P.CoversSplit 26 10 13798 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13798 : P.leaf 36 13798 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13798) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13798) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13798 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13799 : P.CoversSplit 26 10 13799 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13799 : P.leaf 36 13799 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13799) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13799) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13799 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13804 : P.CoversSplit 26 10 13804 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13804 : P.leaf 36 13804 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13804) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13804) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13804 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13805 : P.CoversSplit 26 10 13805 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13805 : P.leaf 36 13805 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13805) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13805) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13805 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13807 : P.CoversSplit 26 10 13807 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13807 : P.leaf 36 13807 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13807) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13807) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13807 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13808 : P.CoversSplit 26 10 13808 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [482]) (by decide +kernel)

theorem h13808 : P.leaf 36 13808 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13808) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13808) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13808 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13809 : P.CoversSplit 26 10 13809 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [482]) (by decide +kernel)

theorem h13809 : P.leaf 36 13809 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13809) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13809) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13809 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13811 : P.CoversSplit 26 10 13811 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [482]) (by decide +kernel)

theorem h13811 : P.leaf 36 13811 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13811) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13811) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13811 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13812 : P.CoversSplit 26 10 13812 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13812 : P.leaf 36 13812 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13812) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13812) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13812 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13813 : P.CoversSplit 26 10 13813 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13813 : P.leaf 36 13813 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13813) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13813) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13813 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13814 : P.CoversSplit 26 10 13814 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13814 : P.leaf 36 13814 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13814) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13814) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13814 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13815 : P.CoversSplit 26 10 13815 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13815 : P.leaf 36 13815 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13815) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13815) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13815 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13820 : P.CoversSplit 26 10 13820 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13820 : P.leaf 36 13820 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13820) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13820) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13820 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13821 : P.CoversSplit 26 10 13821 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13821 : P.leaf 36 13821 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13821) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13821) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13821 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13823 : P.CoversSplit 26 10 13823 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1266]) (by decide +kernel)

theorem h13823 : P.leaf 36 13823 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13823) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13823) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13823 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13906 : P.CoversSplit 26 10 13906 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [467]) (by decide +kernel)

theorem h13906 : P.leaf 36 13906 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13906) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13906) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13906 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13907 : P.CoversSplit 26 10 13907 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h13907 : P.leaf 36 13907 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13907) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13907) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13907 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover13910 : P.CoversSplit 26 10 13910 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [1272]) (by decide +kernel)

theorem h13910 : P.leaf 36 13910 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 13910) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 13910) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover13910 (by decide) (by decide) (by decide +kernel)
  decide +kernel

def seg : List (ℕ × ℕ) := [(13687, 720), (13688, 720), (13689, 720), (13690, 720), (13691, 720), (13692, 720), (13693, 720), (13694, 720), (13695, 720), (13792, 360), (13793, 720), (13795, 360), (13796, 720), (13797, 720), (13798, 720), (13799, 720), (13804, 360), (13805, 720), (13807, 360), (13808, 360), (13809, 720), (13811, 360), (13812, 720), (13813, 720), (13814, 720), (13815, 720), (13820, 360), (13821, 720), (13823, 360), (13906, 720), (13907, 720), (13910, 720)]

theorem segOK : checkSeg 20 perms 13687 13911 seg = true :=
  checkSeg_of_cols colsOK (by decide +kernel)

theorem total : OrbitSeg 20 perms (P.leaf 36) 13687 13911 20160 0 :=
  OrbitSeg.of_checkSum segOK (by decide +kernel) (W' := 0)
    (SegSum.cons (w := 720) h13687 (SegSum.cons (w := 720) h13688 (SegSum.cons (w := 720) h13689 (SegSum.cons (w := 720) h13690 (SegSum.cons (w := 720) h13691 (SegSum.cons (w := 720) h13692 (SegSum.cons (w := 720) h13693 (SegSum.cons (w := 720) h13694 (SegSum.cons (w := 720) h13695 (SegSum.cons (w := 360) h13792 (SegSum.cons (w := 720) h13793 (SegSum.cons (w := 360) h13795 (SegSum.cons (w := 720) h13796 (SegSum.cons (w := 720) h13797 (SegSum.cons (w := 720) h13798 (SegSum.cons (w := 720) h13799 (SegSum.cons (w := 360) h13804 (SegSum.cons (w := 720) h13805 (SegSum.cons (w := 360) h13807 (SegSum.cons (w := 360) h13808 (SegSum.cons (w := 720) h13809 (SegSum.cons (w := 360) h13811 (SegSum.cons (w := 720) h13812 (SegSum.cons (w := 720) h13813 (SegSum.cons (w := 720) h13814 (SegSum.cons (w := 720) h13815 (SegSum.cons (w := 360) h13820 (SegSum.cons (w := 720) h13821 (SegSum.cons (w := 360) h13823 (SegSum.cons (w := 720) h13906 (SegSum.cons (w := 720) h13907 (SegSum.cons (w := 720) h13910 (show SegSum (P.leaf 36) [] 0 from rfl))))))))))))))))))))))))))))))))) (by decide)

end RACert.S6N0.C0.S24
