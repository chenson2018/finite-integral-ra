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

namespace RACert.S6N0.C0.S13

open RACert RACert.Problem

theorem cover7358 : P.CoversSplit 26 10 7358 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7358 : P.leaf 36 7358 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7358) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7358) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7358 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7359 : P.CoversSplit 26 10 7359 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7359 : P.leaf 36 7359 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7359) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7359) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7359 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7368 : P.CoversSplit 26 10 7368 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7368 : P.leaf 36 7368 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7368) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7368) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7368 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7369 : P.CoversSplit 26 10 7369 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7369 : P.leaf 36 7369 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7369) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7369) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7369 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7370 : P.CoversSplit 26 10 7370 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7370 : P.leaf 36 7370 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7370) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7370) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7370 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7371 : P.CoversSplit 26 10 7371 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7371 : P.leaf 36 7371 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7371) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7371) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7371 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7374 : P.CoversSplit 26 10 7374 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7374 : P.leaf 36 7374 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7374) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7374) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7374 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7375 : P.CoversSplit 26 10 7375 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7375 : P.leaf 36 7375 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7375) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7375) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7375 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7386 : P.CoversSplit 26 10 7386 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7386 : P.leaf 36 7386 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7386) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7386) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7386 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7387 : P.CoversSplit 26 10 7387 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7387 : P.leaf 36 7387 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7387) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7387) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7387 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7388 : P.CoversSplit 26 10 7388 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7388 : P.leaf 36 7388 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7388) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7388) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7388 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7389 : P.CoversSplit 26 10 7389 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7389 : P.leaf 36 7389 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7389) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7389) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7389 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7390 : P.CoversSplit 26 10 7390 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7390 : P.leaf 36 7390 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7390) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7390) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7390 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7391 : P.CoversSplit 26 10 7391 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7391 : P.leaf 36 7391 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7391) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7391) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7391 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7422 : P.CoversSplit 26 10 7422 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7422 : P.leaf 36 7422 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7422) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7422) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7422 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7423 : P.CoversSplit 26 10 7423 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7423 : P.leaf 36 7423 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7423) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7423) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7423 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7571 : P.CoversSplit 26 10 7571 0x8000000000000000000000000000000000000000000000000000000000000001000000000000000000000400000000000000000000000000000000000000000100000000000000000000000000000000000000000020000000000000000000010000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [433, 481, 489, 530, 538, 629, 636, 922, 930]) (by decide +kernel)

theorem h7571 : P.leaf 36 7571 = 516852 := by
  apply leaf_weighted (k := 26) (d := 10) (H := 7571) (keep := keep0) (twice := twice0) rows (by decide) (by decide) bal0 (invRow0 (H := 7571) (by decide) (by decide +kernel))
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7571) (weight := rowWeight keep0 twice0) (xs := [256, 341, 512, 682, 768, 1023]) check rows elimOK (by decide) (by decide) cover7571 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7572 : P.CoversSplit 26 10 7572 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [537]) (by decide +kernel)

theorem h7572 : P.leaf 36 7572 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7572) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7572) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7572 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7573 : P.CoversSplit 26 10 7573 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [537]) (by decide +kernel)

theorem h7573 : P.leaf 36 7573 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7573) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7573) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7573 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7575 : P.CoversSplit 26 10 7575 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [537]) (by decide +kernel)

theorem h7575 : P.leaf 36 7575 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7575) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7575) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7575 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7580 : P.CoversSplit 26 10 7580 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [531]) (by decide +kernel)

theorem h7580 : P.leaf 36 7580 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7580) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7580) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7580 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7581 : P.CoversSplit 26 10 7581 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [531]) (by decide +kernel)

theorem h7581 : P.leaf 36 7581 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7581) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7581) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7581 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7583 : P.CoversSplit 26 10 7583 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [531]) (by decide +kernel)

theorem h7583 : P.leaf 36 7583 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7583) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7583) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7583 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7588 : P.CoversSplit 26 10 7588 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [929]) (by decide +kernel)

theorem h7588 : P.leaf 36 7588 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7588) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7588) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7588 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7589 : P.CoversSplit 26 10 7589 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [929]) (by decide +kernel)

theorem h7589 : P.leaf 36 7589 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7589) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7589) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7589 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7590 : P.CoversSplit 26 10 7590 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [929]) (by decide +kernel)

theorem h7590 : P.leaf 36 7590 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7590) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7590) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7590 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7591 : P.CoversSplit 26 10 7591 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [929]) (by decide +kernel)

theorem h7591 : P.leaf 36 7591 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7591) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7591) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7591 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7592 : P.CoversSplit 26 10 7592 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7592 : P.leaf 36 7592 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7592) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7592) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7592 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7593 : P.CoversSplit 26 10 7593 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7593 : P.leaf 36 7593 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7593) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7593) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7593 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7594 : P.CoversSplit 26 10 7594 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7594 : P.leaf 36 7594 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7594) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7594) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7594 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7595 : P.CoversSplit 26 10 7595 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7595 : P.leaf 36 7595 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7595) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7595) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7595 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7596 : P.CoversSplit 26 10 7596 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7596 : P.leaf 36 7596 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7596) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7596) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7596 (by decide) (by decide) (by decide +kernel)
  decide +kernel

def seg : List (ℕ × ℕ) := [(7358, 360), (7359, 360), (7368, 180), (7369, 180), (7370, 720), (7371, 720), (7374, 360), (7375, 360), (7386, 360), (7387, 360), (7388, 360), (7389, 360), (7390, 720), (7391, 720), (7422, 180), (7423, 180), (7571, 45), (7572, 360), (7573, 720), (7575, 360), (7580, 180), (7581, 360), (7583, 180), (7588, 360), (7589, 360), (7590, 720), (7591, 720), (7592, 360), (7593, 360), (7594, 720), (7595, 720), (7596, 720)]

theorem segOK : checkSeg 20 perms 7358 7597 seg = true :=
  checkSeg_of_cols colsOK (by decide +kernel)

theorem total : OrbitSeg 20 perms (P.leaf 36) 7358 7597 13725 23258340 :=
  OrbitSeg.of_checkSum segOK (by decide +kernel) (W' := 23258340)
    (SegSum.cons (w := 360) h7358 (SegSum.cons (w := 360) h7359 (SegSum.cons (w := 180) h7368 (SegSum.cons (w := 180) h7369 (SegSum.cons (w := 720) h7370 (SegSum.cons (w := 720) h7371 (SegSum.cons (w := 360) h7374 (SegSum.cons (w := 360) h7375 (SegSum.cons (w := 360) h7386 (SegSum.cons (w := 360) h7387 (SegSum.cons (w := 360) h7388 (SegSum.cons (w := 360) h7389 (SegSum.cons (w := 720) h7390 (SegSum.cons (w := 720) h7391 (SegSum.cons (w := 180) h7422 (SegSum.cons (w := 180) h7423 (SegSum.cons (w := 45) h7571 (SegSum.cons (w := 360) h7572 (SegSum.cons (w := 720) h7573 (SegSum.cons (w := 360) h7575 (SegSum.cons (w := 180) h7580 (SegSum.cons (w := 360) h7581 (SegSum.cons (w := 180) h7583 (SegSum.cons (w := 360) h7588 (SegSum.cons (w := 360) h7589 (SegSum.cons (w := 720) h7590 (SegSum.cons (w := 720) h7591 (SegSum.cons (w := 360) h7592 (SegSum.cons (w := 360) h7593 (SegSum.cons (w := 720) h7594 (SegSum.cons (w := 720) h7595 (SegSum.cons (w := 720) h7596 (show SegSum (P.leaf 36) [] 0 from rfl))))))))))))))))))))))))))))))))) (by decide)

end RACert.S6N0.C0.S13
