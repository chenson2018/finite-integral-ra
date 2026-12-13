/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Disjoint
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Three colours on a return in 79₈₃

Under a proper three-colouring of the red graph, every sufficiently extreme
return uses only two colours. We check the finite elimination of potential
labels between the 22 types of old points, then use the separator theorem.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

namespace Three

-- Each decimal row lists the labels to h, l, w and the colour, in that order.
private def row (i : ℕ) : ℕ :=
  [1411,1421,1441,1442,2132,2142,2411,2421,2441,2442,3110,
   3120,3130,3132,3210,3220,3230,3232,3410,3411,3420,3421].getD i 0

private def hi (i : ℕ) := row i / 1000
private def lo (i : ℕ) := row i / 100 % 10
private def mid (i : ℕ) := row i / 10 % 10
private def col (i : ℕ) := row i % 10

private theorem classify :
    ∀ a b c : Fin 5, ∀ k : Fin 3,
      (Red a.val ∨ a.val = 3) → (Red b.val ∨ b.val = 4) → c.val ≠ 0 →
      (Red a.val → k.val ≠ 0) → (Red b.val → k.val ≠ 1) → (Red c.val → k.val ≠ 2) →
      code.cyc a.val 2 b.val = true → code.cyc a.val 3 c.val = true →
      code.cyc c.val 3 b.val = true →
      ∃ i : Fin 22, hi i = a.val ∧ lo i = b.val ∧ mid i = c.val ∧ col i = k.val := by
  unfold Red
  decide +kernel

-- Six tables, each with 22 rows of four 22-bit sets. Bit j in slot (i,d)
-- allows label d from type i to type j. Table zero covers triangle tests.
-- Each later table may omit an edge only if a legal product has no common
-- witness type in the preceding table.
-- The entries are in source type order. Each packs the target sets for
-- labels 1 to 4 from least to most significant. To reproduce the tables,
-- start with all edges passing initial and drop every edge passing deleted.
private def table (n i : ℕ) : ℕ :=
  [
   [0xfffffffffff4ee8c033000,0xfffffffffff0cc8c077400,0xffffffccfef5ff8c17fc00,
    0xffffffccfeff77703ddc00,0xfff34fffffff70003c0007,0xffffffccfeff70003c0007,
    0xfffffffffff4ee00033008,0xfffffffffff0cc00077408,0xffffffccfef5ff0017fc08,
    0xffffffccfeff77003ddc07,0xfffffffffff880e380030c,0xfffffffffff080c308034d,
    0xfff34ffffffa80f3e803cf,0xfff34fffffff7071fc01c7,0xfffffffffff800e380233c,
    0xfffffffffff000c308237d,0xfff34ffffffa00f3e823ff,0xfff34fffffff0071fc1dc7,
    0xfffffffffff888ef82233c,0xfffffffffff4ee8e033238,0xfffffffffff088cf0a237d,
    0xfffffffffff0cc8e077638],
   [0xf0030fc00c340e04033000,0xf00f3fc03cf08c8c075400,0xf88dfbc036e58f8c17fc00,
    0xaccdfa8036eb55503ddc00,0x0cc0403333c75000380007,0x0cccf00032c77000380006,
    0xf00f3fc03cf46e00032008,0xf0030fc00c30cc00074000,0xf88dfbc036e5ff0017e008,
    0xaccdfa8036ef7700399806,0xf33003ccc008000380030c,0xfff003ffc0008083080345,
    0xfde043f7a38a8083e803cf,0x5de04177b3c750517c01c7,0xfff003ffc0080063802338,
    0xf33003ccc00000c3080360,0xfde043f7a38a00f3e823f8,0x5de04177b3cf0071f41986,
    0xfff71fffdc78886382233c,0xf77f3fddfcf46e8e033238,0xfff71fffdc7088cf0a2375,
    0xf77f3fddfcf0cc8e075608],
   [0x0000000000000c00032000,0xf0051bc014608c00075000,0xf8855bc014658e0017fc00,
    0xacc86280208b55003ddc00,0x0000000030c70000380000,0x0cc0000000070000380000,
    0xf0051bc014644e00032000,0x0000000000008c00030000,0xf8855bc01465ff00176000,
    0xacc86280208f7700399800,0x0000000000000003000308,0xf56003d580000083080344,
    0xf56003d5a28a0083a803cf,0x5880016232c700517c01c7,0xf56003d580080043800308,
    0x0000000000000083000300,0xf56003d5a28a00f3e80348,0x5880016232cf0071f40186,
    0xfde51bf79468884382233c,0xf56d3bd5b4e44e8e033238,0xfde51bf7946088cf0a2374,
    0xf56d3bd5b4e0cc8e075208],
   [0x0000000000000000000000,0x5000014000008800040000,0x5884114010458800162000,
    0xacc82280208b5400391800,0x0000000000000000000000,0x0000000000000000000000,
    0x5000014000040000022000,0x0000000000000000000000,0x5884114010458800162000,
    0xacc82280208b5400391800,0x0000000000000000000000,0xa000028000000082080000,
    0xa4400291208a0082280208,0x5880016230c70051340106,0xa000028000080000000208,
    0x0000000000000000000000,0xa4400291208a0082280208,0x5880016230c70051340106,
    0xf8851be21468884182230c,0xf56823d5a0844682033208,0xf8851be2146088c30a2144,
    0xf56823d5a080cc82055208],
   [0x0000000000000000000000,0x0000000000008800000000,0x5884114010458800162000,
    0xacc82280208b5400391800,0x0000000000000000000000,0x0000000000000000000000,
    0x0000000000000000022000,0x0000000000000000000000,0x5884114010458800162000,
    0xacc82280208b5400391800,0x0000000000000000000000,0x0000000000000082000000,
    0xa4400291208a0082280208,0x5880016230c70051340106,0x0000000000000000000208,
    0x0000000000000000000000,0xa4400291208a0082280208,0x5880016230c70051340106,
    0x588411621048884102230c,0xa448229120844482033208,0x58841162104088c30a2104,
    0xa44822912080cc82051208],
   [0x0000000000000000000000,0x0000000000000000000000,0x5884114010458800162000,
    0xacc82280208a4400291000,0x0000000000000000000000,0x0000000000000000000000,
    0x0000000000000000000000,0x0000000000000000000000,0x5884114010458800162000,
    0xacc82280208a4400291000,0x0000000000000000000000,0x0000000000000000000000,
    0xa4400291208a0082280208,0x5880016230c50041140104,0x0000000000000000000000,
    0x0000000000000000000000,0xa4400291208a0082280208,0x5880016230c50041140104,
    0x5884116210408841022104,0xa448229120804482011208,0x5884116210408841022104,
    0xa448229120804482011208]].getD n [] |>.getD i 0

private def mask (n i d : ℕ) := (table n i >>> (22 * (d-1))) &&& 0x3fffff
private def live (n i d j : ℕ) := (mask n i d).testBit j
private def labels := [1,2,3,4]

private def initial (i d j : ℕ) : Bool :=
  !(d ≤ 2 && col i == col j) && code.cyc d (hi j) (hi i) &&
    code.cyc d (lo j) (lo i) && code.cyc d (mid j) (mid i)

private def deleted (n i d j : ℕ) : Bool :=
  labels.any fun a ↦ labels.any fun b ↦
    code.cyc a (code.conv b) d && (mask n i a &&& mask n j b == 0)

private def check (p : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range 22).all fun i ↦ labels.all fun d ↦ (List.range 22).all fun j ↦ p i d j

private theorem start : check (fun i d j ↦ !initial i d j || live 0 i d j) = true := by
  decide +kernel

private theorem advance : ∀ n : Fin 5, check (fun i d j ↦
    !live n i d j || live (n.val+1) i d j || deleted n i d j) = true := by
  decide +kernel

private theorem finish : check (fun i d j ↦
    !live 5 i d j || d > 2 || mid i > 2 || mid j > 2) = true := by
  decide +kernel

private theorem useCheck {p : ℕ → ℕ → ℕ → Bool} (ok : check p = true)
    (i j : Fin 22) {d : ℕ} (hd : d ∈ labels) : p i d j = true := by
  simp only [check,List.all_eq_true,List.mem_range] at ok
  exact ok i i.isLt d hd j j.isLt

variable {X : Type*} (M : code.Rep X)

private theorem survives (t : X → Fin 22)
    (init : ∀ x y, M.L x y ≠ 0 → initial (t x) (M.L x y) (t y) = true)
    (n : ℕ) (hn : n ≤ 5) (x y : X) (nz : M.L x y ≠ 0) :
    live n (t x) (M.L x y) (t y) = true := by
  have lt : M.L x y < 5 := M.lt x y
  have lab : M.L x y ∈ labels := by simp [labels]; omega
  induction n generalizing x y with
  | zero =>
    have a := useCheck start (t x) (t y) lab
    simpa only [init x y nz,Bool.not_true,Bool.false_or] using a
  | succ n ih =>
    have le : n ≤ 5 := by omega
    have prev (u v) (e : M.L u v ≠ 0) := ih le u v e (M.lt u v)
      (by have : M.L u v < 5 := M.lt u v; simp [labels]; omega)
    have a := useCheck (advance ⟨n,hn⟩) (t x) (t y) lab
    simp only [prev x y nz,Bool.not_true,Bool.false_or,Bool.or_eq_true] at a
    refine a.resolve_right ?_
    intro del
    simp only [deleted,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at del
    obtain ⟨r,hr,s,hs,ok,disj⟩ := del
    simp [labels] at hr hs
    have sl : s < code.k := by change s < 5; omega
    obtain ⟨z,xz,zy⟩ := M.wit x y r _ (by change r < 5; omega)
      (sound.lawful.conv_lt sl) ok
    have yz := M.L_conv sound.lawful z y
    rw [zy,sound.lawful.conv_conv sl] at yz
    have u := prev x z (by omega)
    have v := prev y z (by omega)
    rw [xz] at u
    rw [yz] at v
    unfold live at u v
    have bit := congrArg (fun m : ℕ ↦ m.testBit (t z).val) disj
    simp only [Nat.testBit_and,u,v,Nat.zero_testBit] at bit
    contradiction

private theorem separate (t : X → Fin 22)
    (init : ∀ x y, M.L x y ≠ 0 → initial (t x) (M.L x y) (t y) = true) :
    Independent M (fun x ↦ Red (mid (t x))) := by
  intro x y rx ry r
  have lab : M.L x y ∈ labels := by simp [labels]; unfold Red at r; omega
  have ok := useCheck finish (t x) (t y) lab
  have alive := survives M t init 5 le_rfl x y (by unfold Red at r; omega)
  simp only [alive,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at ok
  unfold Red at rx ry r
  omega

end Three

/-- A proper colouring of the undirected red graph with at most three colours. -/
def ProperThree {X : Type*} (M : code.Rep X) (k : X → Fin 3) :=
  ∀ x y, Red (M.L x y) → k x ≠ k y

/-- A failure of colourability with a fixed finite palette is witnessed
on a finite sample. -/
theorem finitePalette {X : Type*} (M : code.Rep X) (n : ℕ)
    (none : ∀ k : X → Fin n, ¬ (∀ x y, Red (M.L x y) → k x ≠ k y)) :
    ∃ F : Finset X, ∀ k : X → Fin n, ∃ x ∈ F, ∃ y ∈ F, Red (M.L x y) ∧ k x = k y := by
  classical
  open Filter in
    by_contra! no
    choose col good using no
    let U := Ultrafilter.of (atTop : Filter (Finset X))
    let f : Filter (Finset X) := U
    have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
    have mem (x : X) : ∀ᶠ F in f, x ∈ F :=
      ((eventually_ge_atTop ({x} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
        fun _ sub ↦ sub (Finset.mem_singleton_self x)
    have pick (x : X) : ∃ i, ∀ᶠ F in f, col F x = i :=
      Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun F ↦ ⟨_,rfl⟩)
    choose k eq using pick
    apply none k
    intro x y r e
    obtain ⟨F,hx,hy,a,b⟩ := ((mem x).and ((mem y).and ((eq x).and (eq y)))).exists
    exact good F x hx y hy r (a.trans (e.trans b.symm))

/-- A failure of three-colourability is witnessed on a finite sample. -/
theorem finiteObstruction {X : Type*} (M : code.Rep X)
    (none : ∀ k, ¬ ProperThree M k) :
    ∃ F : Finset X, ∀ k : X → Fin 3, ∃ x ∈ F, ∃ y ∈ F, Red (M.L x y) ∧ k x = k y :=
  finitePalette M 3 none

namespace Three

variable {X : Type*} (M : code.Rep X)

private theorem fixed [Nonempty X] (k : X → Fin 3) (proper : ProperThree M k) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w → M.L l h = 1 →
      k h = 0 → k l = 1 → k w ≠ 2 := by
  classical
  by_contra no
  push Not at no
  choose l h w spec edge kh kl kw using no
  obtain ⟨S,inf,hit⟩ := recurrentReturns M l h w spec
  obtain ⟨x,wx,y,wy,xy⟩ := inf.nonempty
  choose D sub red using hit
  let H (F) := h (D F)
  let L (F) := l (D F)
  let W (F) := w (D F)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have mem (z : X) : ∀ᶠ F in f, z ∈ F :=
    ((eventually_ge_atTop {z}).filter_mono (Ultrafilter.of_le _)).mono
      fun _ ge ↦ ge (Finset.mem_singleton_self z)
  have pick (z : X) : ∃ i : Fin 22, ∀ᶠ F in f,
      hi i = M.L z (H F) ∧ lo i = M.L z (L F) ∧ mid i = M.L z (W F) ∧ col i = (k z).val := by
    apply Ultrafilter.eventually_exists_iff.mp
    filter_upwards [mem z] with F hz
    have r := spec (D F)
    have high := r.high z (sub F hz)
    have low := r.low z (sub F hz)
    have nz : M.L z (W F) ≠ 0 := by
      intro e
      rw [(M.eq_zero_iff _ _).mp e,flip M (.inl rfl) r.up] at high
      unfold Red at high
      omega
    have hl : M.L (H F) (L F) = 2 := by
      rw [M.L_conv sound.lawful (L F) (H F),edge (D F)]
      decide
    have a := M.cyc z (L F) (H F)
    have b := M.cyc z (W F) (H F)
    have c := M.cyc z (L F) (W F)
    rw [hl] at a
    rw [show M.L (H F) (W F) = 3 from r.up] at b
    rw [show M.L (W F) (L F) = 3 from r.down] at c
    exact classify ⟨_,M.lt _ _⟩ ⟨_,M.lt _ _⟩ ⟨_,M.lt _ _⟩ (k z) high low nz
      (fun rz e ↦ proper z _ rz ((Fin.ext e).trans (kh (D F)).symm))
      (fun rz e ↦ proper z _ rz ((Fin.ext e).trans (kl (D F)).symm))
      (fun rz e ↦ proper z _ rz ((Fin.ext e).trans (kw (D F)).symm)) a b c
  choose t ev using pick
  have init (u v) (_ : M.L u v ≠ 0) : initial (t u) (M.L u v) (t v) = true := by
    obtain ⟨F,⟨hu,lu,wu,cu⟩,hv,lv,wv,cv⟩ := ((ev u).and (ev v)).exists
    simp only [initial,hu,hv,lu,lv,wu,wv,cu,cv,M.cyc,Bool.and_true,Bool.not_eq_true',
      Bool.and_eq_false_imp,decide_eq_true_eq,beq_eq_false_iff_ne]
    intro le e
    apply proper u v _ (Fin.ext e)
    unfold Red
    omega
  have inside (z) (hz : z ∈ S) : Red (mid (t z)) := by
    obtain ⟨F,hz',_,_,eq,_⟩ := ((mem z).and (ev z)).exists
    rw [eq]
    exact red F z hz' hz
  exact separate M t init x y (inside x wx) (inside y wy) xy

private def swap (d : ℕ) := if d = 1 then 2 else if d = 2 then 1 else d

private theorem invol (d : ℕ) : swap (swap d) = d := by unfold swap; split_ifs <;> omega

private theorem mapped (a b c : ℕ) (ha : a < code.k) (hb : b < code.k)
    (hc : c < code.k) (ok : code.cyc a b c = true) :
    code.cyc (swap a) (swap b) (swap c) = true := by
  have all : ∀ i j k : Fin 5, code.cyc i j k = true →
      code.cyc (swap i) (swap j) (swap k) = true := by decide +kernel
  exact all ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ok

private theorem bound {i : ℕ} (lt : i < code.k) : swap i < code.k := by
  change i < 5 at lt
  change swap i < 5
  unfold swap
  split_ifs <;> omega

private def reversed : code.Rep X where
  L x y := swap (M.L x y)
  lt x y := bound (M.lt x y)
  eq_zero_iff x y := by
    rw [← M.eq_zero_iff]
    exact ⟨fun e ↦ (invol _).symm.trans (congrArg swap e),congrArg swap⟩
  cyc x y z := mapped _ _ _ (M.lt x z) (M.lt z y) (M.lt x y) (M.cyc x y z)
  wit x y a b ha hb ok := by
    have e := mapped a b _ ha hb (bound (M.lt x y)) ok
    rw [invol] at e
    obtain ⟨z,h,k⟩ := M.wit x y _ _ (bound ha) (bound hb) e
    exact ⟨z,by rw [h,invol],by rw [k,invol]⟩

private theorem redSwap {d : ℕ} : Red (swap d) ↔ Red d := by
  unfold swap Red
  split_ifs <;> omega

private theorem both [Nonempty X] (k : X → Fin 3) (proper : ProperThree M k) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w → k h = 0 → k l = 1 → k w ≠ 2 := by
  classical
  obtain ⟨A,a⟩ := fixed M k proper
  obtain ⟨B,b⟩ := fixed (reversed M) k (fun x y r ↦ proper x y (redSwap.mp r))
  refine ⟨A ∪ B,fun l h w r ↦ ?_⟩
  rcases r.edge with lh | lh
  · exact a l h w ⟨r.edge,r.up,r.down,fun x e ↦ r.low x (Finset.mem_union_left _ e),
      fun x e ↦ r.high x (Finset.mem_union_left _ e)⟩ lh
  · refine b l h w ⟨redSwap.mpr r.edge,?_,?_,?_,?_⟩ ?_
    · change swap (M.L h w) = 3
      rw [r.up]; rfl
    · change swap (M.L w l) = 3
      rw [r.down]; rfl
    · intro x e
      exact (r.low x (Finset.mem_union_right _ e)).imp redSwap.mpr (congrArg swap)
    · intro x e
      exact (r.high x (Finset.mem_union_right _ e)).imp redSwap.mpr (congrArg swap)
    · change swap (M.L l h) = 1
      rw [lh]; rfl

end Three

/-- Every sufficiently extreme return in a proper three-colouring uses just
two colours. Its middle point has the colour of one of the two extremes. -/
theorem twoColours {X : Type*} [Nonempty X] (M : code.Rep X) (k : X → Fin 3)
    (proper : ProperThree M k) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w → k w = k h ∨ k w = k l := by
  classical
  have each (i j : Fin 3) : ∃ F : Finset X, ∀ l h w, Return M F l h w →
      k h = i → k l = j → k w = i ∨ k w = j := by
    by_cases e : i = j
    · exact ⟨∅,fun l h w r u v ↦ (proper l h r.edge (v.trans (u.trans e).symm)).elim⟩
    let p (a : Fin 3) : Fin 3 := if a = i then 0 else if a = j then 1 else 2
    have inj : Function.Injective p := by
      intro a b eq
      unfold p at eq
      split_ifs at eq <;> omega
    obtain ⟨F,ok⟩ := Three.both M (p ∘ k) (fun x y r eq ↦ proper x y r (inj eq))
    refine ⟨F,fun l h w r u v ↦ ?_⟩
    by_contra! no
    exact ok l h w r (by simp [p,u]) (by simp [p,v,Ne.symm e]) (by simp [p,no.1,no.2])
  choose F ok using each
  refine ⟨Finset.univ.biUnion fun i ↦ Finset.univ.biUnion (F i),fun l h w r ↦ ?_⟩
  have sub (x) (hx : x ∈ F (k h) (k l)) :
      x ∈ Finset.univ.biUnion (fun i ↦ Finset.univ.biUnion (F i)) :=
    Finset.mem_biUnion.mpr ⟨k h,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨k l,Finset.mem_univ _,hx⟩⟩
  exact ok (k h) (k l) l h w ⟨r.edge,r.up,r.down,
    fun x hx ↦ r.low x (sub x hx),fun x hx ↦ r.high x (sub x hx)⟩ rfl rfl

end RACatalog.S0N2.RA79
