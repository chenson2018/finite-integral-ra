/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SilentPairs

/-!
# Silent probes with a blue comparison have the same neighbours

Only three mixed returns are needed. The two at H have opposite signs.
The one at J has the same sign as the first return at H.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ}
  {H J L W N V T U : Ultrafilter X}

private theorem choices (k : Blue b) (r : Red d) {P : Ultrafilter X}
    (e : Escapes P) (M : code.Rep X) (Q : Ultrafilter X) :
    first M Q P = d ∨ first M Q P = 3 - d ∨
    first M Q P = b ∨ first M Q P = 7 - b := by
  have t := rangeFirst e M Q
  unfold Blue at k
  unfold Red at r
  omega

/- The propositions xy₁, xy₂, xy₃, xy₄ mean that the ordered entry
   from X to Y is d, its reverse, b, or its reverse respectively. -/
private theorem incompatible
    {hj₃ hw₂ hv₁ ht₄ hu₁ hu₂ hu₃ hu₄ jh₃ jw₁ jw₄ jn₄ : Prop}
    {jv₁ jv₂ jv₃ jv₄ ju₂ lj₁ lj₂ lj₃ lj₄ ll₁ ll₂ ll₃ : Prop}
    {ll₄ lw₁ lw₂ lw₃ lw₄ ln₁ ln₂ ln₃ ln₄ lv₃ lu₁ lu₂ : Prop}
    {lu₃ lu₄ wn₁ wn₂ wn₃ wn₄ wv₁ wv₂ wv₃ wv₄ wt₁ wt₂ : Prop}
    {wt₃ wt₄ wu₁ wu₂ wu₃ wu₄ nl₁ nl₂ nl₃ nl₄ nw₃ nn₁ : Prop}
    {nn₂ nn₃ nn₄ nv₁ nv₂ nv₃ nv₄ nt₁ nt₂ nt₃ nt₄ nu₃ : Prop}
    {vl₁ vl₂ vl₃ vl₄ vw₁ vw₂ vw₃ vw₄ vn₁ vn₂ vn₃ vn₄ : Prop}
    {vv₁ vv₂ vv₃ vv₄ vt₁ vt₂ vt₃ vt₄ vu₁ vu₂ vu₃ vu₄ : Prop}
    {th₁ th₂ th₃ th₄ tl₁ tl₂ tl₃ tl₄ tw₃ tn₁ tn₂ tn₃ : Prop}
    {tn₄ tv₁ tv₂ tv₃ tv₄ : Prop}
    (a0 : lw₁ → lj₁ → jw₄)
    (a1 : hv₁ → lv₃)
    (a2 : hu₁ → lu₃)
    (a3 : hw₂ → nw₃)
    (a4 : hu₂ → nu₃)
    (a5 : jw₁ → tw₃)
    (a6 : jv₁ → tv₃)
    (a7 : hj₃ → hu₄ → False)
    (a8 : hu₃ → ht₄ → False)
    (a9 : jh₃ → jw₄ → False)
    (a10 : jh₃ → jv₄ → False)
    (a11 : jv₃ → jn₄ → False)
    (a12 : lj₃ → lu₄ → False)
    (a13 : lw₃ → ll₄ → False)
    (a14 : lv₃ → ln₄ → False)
    (a15 : wv₃ → wn₄ → False)
    (a16 : wu₃ → wt₄ → False)
    (a17 : nw₃ → nl₄ → False)
    (a18 : nv₃ → nn₄ → False)
    (a19 : nu₃ → nt₄ → False)
    (a20 : vw₃ → vl₄ → False)
    (a21 : vv₃ → vn₄ → False)
    (a22 : vu₃ → vt₄ → False)
    (a23 : th₂ → tl₁ → False)
    (a24 : th₁ → tl₁ → False)
    (a25 : th₃ → tv₄ → False)
    (a26 : tw₃ → tl₄ → False)
    (a27 : tv₃ → tn₄ → False)
    (a28 : lw₂ → hw₂ → False)
    (a29 : lu₂ → hu₂ → False)
    (a30 : nv₁ → hv₁ → False)
    (a31 : tv₂ → jv₂ → False)
    (a32 : lv₃ → wv₄ → False)
    (a33 : lu₃ → wu₄ → False)
    (a34 : nw₃ → vw₄ → False)
    (a35 : nu₃ → vu₄ → False)
    (a36 : hw₂ → wv₁ → hv₁ → False)
    (a37 : hw₂ → wu₁ → hu₂ → False)
    (a38 : hw₂ → wu₁ → hu₁ → False)
    (a39 : hv₁ → vw₂ → hw₂ → False)
    (a40 : hv₁ → vv₂ → hv₁ → False)
    (a41 : hv₁ → vv₁ → hv₁ → False)
    (a42 : hv₁ → vu₁ → hu₁ → False)
    (a43 : jw₁ → wv₂ → jv₂ → False)
    (a44 : jw₁ → wv₂ → jv₁ → False)
    (a45 : jw₁ → wu₂ → ju₂ → False)
    (a46 : jv₂ → vw₁ → jw₁ → False)
    (a47 : jv₁ → vw₁ → jw₁ → False)
    (a48 : jv₂ → vu₂ → ju₂ → False)
    (a49 : jv₁ → vu₂ → ju₂ → False)
    (a50 : lj₂ → jw₁ → lw₁ → False)
    (a51 : lw₁ → wn₂ → ln₂ → False)
    (a52 : lv₃ → vw₃ → lw₄ → False)
    (a53 : wn₁ → nt₂ → wt₂ → False)
    (a54 : wn₁ → nt₂ → wt₁ → False)
    (a55 : nw₃ → wv₃ → nv₄ → False)
    (a56 : nn₂ → nn₂ → nn₂ → False)
    (a57 : nv₂ → vl₂ → nl₂ → False)
    (a58 : nv₂ → vl₁ → nl₂ → False)
    (a59 : nv₂ → vl₁ → nl₁ → False)
    (a60 : nt₁ → tl₂ → nl₁ → False)
    (a61 : vl₂ → ln₁ → vn₁ → False)
    (a62 : vl₂ → lu₁ → vu₁ → False)
    (a63 : vw₃ → wv₃ → vv₄ → False)
    (a64 : vw₃ → wu₃ → vu₄ → False)
    (a65 : vn₂ → nl₁ → vl₂ → False)
    (a66 : vt₂ → tl₂ → vl₂ → False)
    (a67 : vt₁ → tl₂ → vl₂ → False)
    (a68 : tn₂ → nl₁ → tl₁ → False)
    (a69 : tn₁ → nl₁ → tl₁ → False)
    (a70 : tv₁ → vl₂ → tl₁ → False)
    (a71 : lj₄ → False)
    (a72 : ll₂ → False)
    (a73 : ll₁ → False)
    (a74 : ll₃ → False)
    (a75 : ln₃ → False)
    (a76 : wn₃ → False)
    (a77 : wt₃ → False)
    (a78 : nl₃ → False)
    (a79 : nn₁ → False)
    (a80 : nn₃ → False)
    (a81 : nt₃ → False)
    (a82 : vl₃ → False)
    (a83 : vn₃ → False)
    (a84 : vt₃ → False)
    (a85 : th₄ → False)
    (a86 : tl₃ → False)
    (a87 : tn₃ → False)
    (a88 : hu₁ ∨ hu₂ ∨ hu₃ ∨ hu₄)
    (a89 : jv₁ ∨ jv₂ ∨ jv₃ ∨ jv₄)
    (a90 : lj₁ ∨ lj₂ ∨ lj₃ ∨ lj₄)
    (a91 : ll₁ ∨ ll₂ ∨ ll₃ ∨ ll₄)
    (a92 : lw₁ ∨ lw₂ ∨ lw₃ ∨ lw₄)
    (a93 : ln₁ ∨ ln₂ ∨ ln₃ ∨ ln₄)
    (a94 : lu₁ ∨ lu₂ ∨ lu₃ ∨ lu₄)
    (a95 : wn₁ ∨ wn₂ ∨ wn₃ ∨ wn₄)
    (a96 : wv₁ ∨ wv₂ ∨ wv₃ ∨ wv₄)
    (a97 : wt₁ ∨ wt₂ ∨ wt₃ ∨ wt₄)
    (a98 : wu₁ ∨ wu₂ ∨ wu₃ ∨ wu₄)
    (a99 : nl₁ ∨ nl₂ ∨ nl₃ ∨ nl₄)
    (a100 : nn₁ ∨ nn₂ ∨ nn₃ ∨ nn₄)
    (a101 : nv₁ ∨ nv₂ ∨ nv₃ ∨ nv₄)
    (a102 : nt₁ ∨ nt₂ ∨ nt₃ ∨ nt₄)
    (a103 : vl₁ ∨ vl₂ ∨ vl₃ ∨ vl₄)
    (a104 : vw₁ ∨ vw₂ ∨ vw₃ ∨ vw₄)
    (a105 : vn₁ ∨ vn₂ ∨ vn₃ ∨ vn₄)
    (a106 : vv₁ ∨ vv₂ ∨ vv₃ ∨ vv₄)
    (a107 : vt₁ ∨ vt₂ ∨ vt₃ ∨ vt₄)
    (a108 : vu₁ ∨ vu₂ ∨ vu₃ ∨ vu₄)
    (a109 : th₁ ∨ th₂ ∨ th₃ ∨ th₄)
    (a110 : tl₁ ∨ tl₂ ∨ tl₃ ∨ tl₄)
    (a111 : tn₁ ∨ tn₂ ∨ tn₃ ∨ tn₄)
    (a112 : tv₁ ∨ tv₂ ∨ tv₃ ∨ tv₄)
    (a113 : hj₃)
    (a114 : hw₂)
    (a115 : hv₁)
    (a116 : ht₄)
    (a117 : jh₃)
    (a118 : jw₁)
    (a119 : jn₄)
    (a120 : ju₂)
    : False := by
  grind only

private theorem forbidden {x y z i j k : ℕ} (no : code.cyc i j k ≠ true)
    (ok : code.cyc x y z = true) (a : x = i) (b : y = j) (c : z = k) : False :=
  no (by rwa [← a,← b,← c])

private theorem avoidBlue {P Q : Ultrafilter X} (f : AtEnd M b P) (k : Blue b) :
    first M Q P = 7 - b → False := by
  have := f.colour Q
  unfold Red at this
  unfold Blue at k
  omega

private theorem disagree (k : Blue b) (r : Red d)
    (h : AtEnd M b H) (j : AtEnd M b J)
    (s : Silent M b H) (t : Silent M b J)
    (p : first M H J = b) (q : first M J H = b)
    (m : Mixed M H L W b d) (n : Mixed M H N V b (3 - d))
    (u : Mixed M J T U b d)
    (bad : first M J W = d) : False := by
  have hw := m.sourceMark k r h s
  have hv := n.sourceMark k (rr r) h s
  rw [show 3 - (3 - d) = d by unfold Red at r; omega] at hv
  have ju := u.sourceMark k r j t
  have l := m.lo
  have f := n.lo
  have g := u.lo
  have ht := (g.colour H).resolve_left (s T g)
  have jn := (f.colour J).resolve_left (t N f)
  have lw : first M L W = d → first M L J = d → first M J W = 7 - b :=
    fun a z ↦ aboveFirst k (m.bounds k h).1 j (a.symm ▸ r) (a.trans z.symm)
  have ban0 : code.cyc (3 - d) (3 - d) (3 - d) ≠ true := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide
  have ban1 : code.cyc (3 - d) d (3 - d) ≠ true := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide
  have ban2 : code.cyc (3 - d) d d ≠ true := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide
  have ban3 : code.cyc d (3 - d) (3 - d) ≠ true := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide
  have ban4 : code.cyc d (3 - d) d ≠ true := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide
  have ban5 : code.cyc d d d ≠ true := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide
  have ban6 : code.cyc b b (7 - b) ≠ true := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide
  exact @incompatible
    (first M H J = b) (first M H W = (3 - d)) (first M H V = d)
    (first M H T = (7 - b)) (first M H U = d) (first M H U = (3 - d))
    (first M H U = b) (first M H U = (7 - b)) (first M J H = b)
    (first M J W = d) (first M J W = (7 - b)) (first M J N = (7 - b))
    (first M J V = d) (first M J V = (3 - d)) (first M J V = b)
    (first M J V = (7 - b)) (first M J U = (3 - d)) (first M L J = d)
    (first M L J = (3 - d)) (first M L J = b) (first M L J = (7 - b))
    (first M L L = d) (first M L L = (3 - d)) (first M L L = b)
    (first M L L = (7 - b)) (first M L W = d) (first M L W = (3 - d))
    (first M L W = b) (first M L W = (7 - b)) (first M L N = d)
    (first M L N = (3 - d)) (first M L N = b) (first M L N = (7 - b))
    (first M L V = b) (first M L U = d) (first M L U = (3 - d))
    (first M L U = b) (first M L U = (7 - b)) (first M W N = d)
    (first M W N = (3 - d)) (first M W N = b) (first M W N = (7 - b))
    (first M W V = d) (first M W V = (3 - d)) (first M W V = b)
    (first M W V = (7 - b)) (first M W T = d) (first M W T = (3 - d))
    (first M W T = b) (first M W T = (7 - b)) (first M W U = d)
    (first M W U = (3 - d)) (first M W U = b) (first M W U = (7 - b))
    (first M N L = d) (first M N L = (3 - d)) (first M N L = b)
    (first M N L = (7 - b)) (first M N W = b) (first M N N = d)
    (first M N N = (3 - d)) (first M N N = b) (first M N N = (7 - b))
    (first M N V = d) (first M N V = (3 - d)) (first M N V = b)
    (first M N V = (7 - b)) (first M N T = d) (first M N T = (3 - d))
    (first M N T = b) (first M N T = (7 - b)) (first M N U = b)
    (first M V L = d) (first M V L = (3 - d)) (first M V L = b)
    (first M V L = (7 - b)) (first M V W = d) (first M V W = (3 - d))
    (first M V W = b) (first M V W = (7 - b)) (first M V N = d)
    (first M V N = (3 - d)) (first M V N = b) (first M V N = (7 - b))
    (first M V V = d) (first M V V = (3 - d)) (first M V V = b)
    (first M V V = (7 - b)) (first M V T = d) (first M V T = (3 - d))
    (first M V T = b) (first M V T = (7 - b)) (first M V U = d)
    (first M V U = (3 - d)) (first M V U = b) (first M V U = (7 - b))
    (first M T H = d) (first M T H = (3 - d)) (first M T H = b)
    (first M T H = (7 - b)) (first M T L = d) (first M T L = (3 - d))
    (first M T L = b) (first M T L = (7 - b)) (first M T W = b)
    (first M T N = d) (first M T N = (3 - d)) (first M T N = b)
    (first M T N = (7 - b)) (first M T V = d) (first M T V = (3 - d))
    (first M T V = b) (first M T V = (7 - b))
    (lw)
    (m.below V (n.bounds k h).2)
    (m.below U (u.bounds k j).2)
    (n.below W (m.bounds k h).2)
    (n.below U (u.bounds k j).2)
    (u.below W (m.bounds k h).2)
    (u.below V (n.bounds k h).2)
    (fun a b ↦ forbidden ban6 (u.hw.before H) a rfl b)
    (fun a b ↦ forbidden ban6 (u.wl.before H) a rfl b)
    (fun a b ↦ forbidden ban6 (m.hw.before J) a rfl b)
    (fun a b ↦ forbidden ban6 (n.hw.before J) a rfl b)
    (fun a b ↦ forbidden ban6 (n.wl.before J) a rfl b)
    (fun a b ↦ forbidden ban6 (u.hw.before L) a rfl b)
    (fun a b ↦ forbidden ban6 (m.wl.before L) a rfl b)
    (fun a b ↦ forbidden ban6 (n.wl.before L) a rfl b)
    (fun a b ↦ forbidden ban6 (n.wl.before W) a rfl b)
    (fun a b ↦ forbidden ban6 (u.wl.before W) a rfl b)
    (fun a b ↦ forbidden ban6 (m.wl.before N) a rfl b)
    (fun a b ↦ forbidden ban6 (n.wl.before N) a rfl b)
    (fun a b ↦ forbidden ban6 (u.wl.before N) a rfl b)
    (fun a b ↦ forbidden ban6 (m.wl.before V) a rfl b)
    (fun a b ↦ forbidden ban6 (n.wl.before V) a rfl b)
    (fun a b ↦ forbidden ban6 (u.wl.before V) a rfl b)
    (fun a b ↦ forbidden ban2 (m.hl.before T) a rfl b)
    (fun a b ↦ forbidden ban5 (m.hl.before T) a rfl b)
    (fun a b ↦ forbidden ban6 (n.hw.before T) a rfl b)
    (fun a b ↦ forbidden ban6 (m.wl.before T) a rfl b)
    (fun a b ↦ forbidden ban6 (n.wl.before T) a rfl b)
    (fun a b ↦ forbidden ban3 (m.hl.after W) rfl a b)
    (fun a b ↦ forbidden ban3 (m.hl.after U) rfl a b)
    (fun a b ↦ forbidden ban2 (n.hl.after V) rfl a b)
    (fun a b ↦ forbidden ban3 (u.hl.after V) rfl a b)
    (fun a b ↦ forbidden ban6 (m.wl.after V) rfl a b)
    (fun a b ↦ forbidden ban6 (m.wl.after U) rfl a b)
    (fun a b ↦ forbidden ban6 (n.wl.after W) rfl a b)
    (fun a b ↦ forbidden ban6 (n.wl.after U) rfl a b)
    (forbidden ban2 (triangle M H W V))
    (forbidden ban1 (triangle M H W U))
    (forbidden ban2 (triangle M H W U))
    (forbidden ban3 (triangle M H V W))
    (forbidden ban4 (triangle M H V V))
    (forbidden ban5 (triangle M H V V))
    (forbidden ban5 (triangle M H V U))
    (forbidden ban3 (triangle M J W V))
    (forbidden ban4 (triangle M J W V))
    (forbidden ban3 (triangle M J W U))
    (forbidden ban2 (triangle M J V W))
    (forbidden ban5 (triangle M J V W))
    (forbidden ban0 (triangle M J V U))
    (forbidden ban3 (triangle M J V U))
    (forbidden ban2 (triangle M L J W))
    (forbidden ban3 (triangle M L W N))
    (forbidden ban6 (triangle M L V W))
    (forbidden ban3 (triangle M W N T))
    (forbidden ban4 (triangle M W N T))
    (forbidden ban6 (triangle M N W V))
    (forbidden ban0 (triangle M N N N))
    (forbidden ban0 (triangle M N V L))
    (forbidden ban1 (triangle M N V L))
    (forbidden ban2 (triangle M N V L))
    (forbidden ban4 (triangle M N T L))
    (forbidden ban2 (triangle M V L N))
    (forbidden ban2 (triangle M V L U))
    (forbidden ban6 (triangle M V W V))
    (forbidden ban6 (triangle M V W U))
    (forbidden ban1 (triangle M V N L))
    (forbidden ban0 (triangle M V T L))
    (forbidden ban3 (triangle M V T L))
    (forbidden ban2 (triangle M T N L))
    (forbidden ban5 (triangle M T N L))
    (forbidden ban4 (triangle M T V L))
    (avoidBlue j k)
    (fun e ↦ noSelf M L (e.symm ▸ rr r))
    (fun e ↦ noSelf M L (e.symm ▸ r))
    (fun e ↦ avoidBlue l (br k) (e.trans (bd k).symm))
    (fun e ↦ avoidBlue f (br k) (e.trans (bd k).symm))
    (fun e ↦ avoidBlue f (br k) (e.trans (bd k).symm))
    (fun e ↦ avoidBlue g (br k) (e.trans (bd k).symm))
    (fun e ↦ avoidBlue l (br k) (e.trans (bd k).symm))
    (fun e ↦ noSelf M N (e.symm ▸ r))
    (fun e ↦ avoidBlue f (br k) (e.trans (bd k).symm))
    (fun e ↦ avoidBlue g (br k) (e.trans (bd k).symm))
    (fun e ↦ avoidBlue l (br k) (e.trans (bd k).symm))
    (fun e ↦ avoidBlue f (br k) (e.trans (bd k).symm))
    (fun e ↦ avoidBlue g (br k) (e.trans (bd k).symm))
    (avoidBlue h k)
    (fun e ↦ avoidBlue l (br k) (e.trans (bd k).symm))
    (fun e ↦ avoidBlue f (br k) (e.trans (bd k).symm))
    (choices k r (u.escapes k j) M H)
    (choices k r (n.escapes k h) M J)
    (choices k r (j.escapes k) M L)
    (choices k r (l.escapes (br k)) M L)
    (choices k r (m.escapes k h) M L)
    (choices k r (f.escapes (br k)) M L)
    (choices k r (u.escapes k j) M L)
    (choices k r (f.escapes (br k)) M W)
    (choices k r (n.escapes k h) M W)
    (choices k r (g.escapes (br k)) M W)
    (choices k r (u.escapes k j) M W)
    (choices k r (l.escapes (br k)) M N)
    (choices k r (f.escapes (br k)) M N)
    (choices k r (n.escapes k h) M N)
    (choices k r (g.escapes (br k)) M N)
    (choices k r (l.escapes (br k)) M V)
    (choices k r (m.escapes k h) M V)
    (choices k r (f.escapes (br k)) M V)
    (choices k r (n.escapes k h) M V)
    (choices k r (g.escapes (br k)) M V)
    (choices k r (u.escapes k j) M V)
    (choices k r (h.escapes k) M T)
    (choices k r (l.escapes (br k)) M T)
    (choices k r (f.escapes (br k)) M T)
    (choices k r (n.escapes k h) M T)
    (p)
    (hw)
    (hv)
    (ht)
    (q)
    (bad)
    (jn)
    (ju)


variable {K : Ultrafilter X}

theorem Silent.sameMark (s : Silent M b H) (t : Silent M b J)
    (k : Blue b) (h : AtEnd M b H) (j : AtEnd M b J)
    (miss : ¬ Red (first M J H)) (r : Red d) (m : Mixed M H L W b d) :
    first M J W = 3 - d := by
  have rev : ¬ Red (first M H J) :=
    fun a ↦ miss (s.incoming t k h a (separate M H J))
  obtain ⟨N,V,n⟩ := mixed (M := M) H k (rr r)
  obtain ⟨T,U,u⟩ := mixed (M := M) J k r
  rcases choices k r (m.escapes k h) M J with a | a | a | a
  · exact (disagree k r h j s t ((j.colour H).resolve_left rev)
      ((h.colour J).resolve_left miss) m n u a).elim
  · exact a
  · exact (t L m.lo (m.belowHits k a)).elim
  exact (miss (m.aboveHits k h a)).elim

/-- A third high probe meeting J must hit H. No silence assumption on K. -/
theorem Silent.common (s : Silent M b H) (t : Silent M b J)
    (k : Blue b) (h : AtEnd M b H) (j : AtEnd M b J)
    (miss : ¬ Red (first M J H)) (v : AtEnd M b K) (a : Red (first M J K)) :
    Red (first M K H) := by
  obtain ⟨L,W,m⟩ := mixed (M := M) H k (rr a)
  have e := s.sameMark t k h j miss (rr a) m
  rw [show 3 - (3 - first M J K) = first M J K by unfold Red at a; omega] at e
  exact m.aboveHits k h (aboveFirst k (m.bounds k h).1 v (e.symm ▸ a) e)

/-- Among silent probes at one end, nonadjacency is transitive. -/
theorem Silent.trans (s : Silent M b H) (t : Silent M b J) (u : Silent M b K)
    (k : Blue b) (h : AtEnd M b H) (j : AtEnd M b J) (v : AtEnd M b K)
    (x : ¬ Red (first M H J)) (y : ¬ Red (first M J K)) :
    ¬ Red (first M H K) := by
  intro a
  have q := t.common s k j h x v a
  exact y (u.incoming t k v q (separate M K J))

end RACatalog.S0N2.RA79.PairSamples
