/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Catalog.Atoms5.S0N2.RA0079
public import Solution.Theory.CycleCode

/-!
# Separators in a representation of 79₈₃

Write red for the two orientations of `r` and blue for the two orientations of `s`.
A block is a set inducing no directed red path of length two. If two blocks cover
the complement of a set W and no forward blue edge runs from the second block to
the first, W must contain a red edge.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

/-- Labels 1 and 2 are red, 3 and 4 are blue. -/
abbrev code : CycleCode := ⟨5, IntegralAtom.convCode 0, 0x16ffbd0fbbde47bdac93decf05041041⟩

/-- Check the numerical table against the catalog definition. -/
def sound : code.Sound ra79 := by
  let r : IntegralAtom (Fin 0) (Fin 2) := .nsymm 0 false
  let s : IntegralAtom (Fin 0) (Fin 2) := .nsymm 1 false
  let R : IntegralAtom (Fin 0) (Fin 2) := .nsymm 0 true
  let S : IntegralAtom (Fin 0) (Fin 2) := .nsymm 1 true
  let G : Finset (IntegralAtom.Cycle (Fin 0) (Fin 2)) :=
    {(s,s,s),(r,r,R),(r,r,s),(r,r,S),(s,s,r),(s,s,R),(s,r,r),(r,s,r),(r,s,s),(s,r,s)}
  have eq : IntegralAtom.cycleCode G = code := by
    change CycleCode.mk _ _ _ = CycleCode.mk _ _ _
    congr 1
    decide +kernel
  rw [← eq]
  exact IntegralAtom.cycleCodeSound G

variable {X : Type*} (M : code.Rep X)

/-- A label of either red orientation. -/
def Red (a : ℕ) := a = 1 ∨ a = 2

/-- At every point one of the red directions is absent inside the block. -/
def Block (P : X → Prop) :=
  ∀ x, P x → ∃ a, Red a ∧ ∀ y, P y → M.L x y ≠ a

/-- There are no red edges in this set. -/
def Independent (P : X → Prop) :=
  ∀ x y, P x → P y → ¬ Red (M.L x y)

variable {b : ℕ} (blue : b = 3 ∨ b = 4)

theorem reverseRed {x y : X} (h : Red (M.L x y)) : Red (M.L y x) := by
  rw [M.L_conv sound.lawful x y]
  rcases h with e | e <;> rw [e] <;> exact (by first | left; decide | right; decide)

theorem sameRed {x y z : X} (h : Red (M.L x z)) (e : M.L x z = M.L y z) :
    ¬ Red (M.L x y) := by
  intro r
  have t := M.cyc x z y
  rw [← e] at t
  rcases h with h | h <;> rcases r with r | r <;> rw [h,r] at t <;> contradiction

include blue in
theorem step {x y z : X} (xy : M.L x y = b) (yz : M.L y z = b)
    (nr : ¬ Red (M.L x z)) : M.L x z = b := by
  have t := M.cyc x z y
  rw [xy,yz] at t
  have bound := M.lt x z
  change M.L x z < 5 at bound
  unfold Red at nr
  have : M.L x z = 0 ∨ M.L x z = 3 ∨ M.L x z = 4 := by omega
  rcases blue with rfl | rfl <;> rcases this with h | h | h <;> rw [h] at t ⊢ <;>
    contradiction

include blue in
theorem middle {x y : X} (r : Red (M.L x y)) :
    ∃ z, M.L x z = b ∧ M.L z y = b := by
  rcases blue with rfl | rfl <;> rcases r with e | e <;>
    exact M.wit _ _ _ _ (by decide) (by decide) (by rw [e]; decide)

include blue in
theorem diagonal {x y z w : X} (xy : M.L x y = b) (yz : M.L y z = b)
    (zw : M.L z w = b) (wx : M.L w x = b) : Red (M.L x z) := by
  by_contra h
  have xz := step M blue xy yz h
  have t := M.cyc z x w
  rw [zw,wx,M.L_conv sound.lawful x z,xz] at t
  rcases blue with rfl | rfl <;> contradiction

include blue in
theorem mixed {x y : X} (xy : M.L x y = b) {a : ℕ} (ha : Red a) :
    ∃ z, M.L x z = a ∧ M.L y z = b := by
  have hlt : a < code.k := by rcases ha with rfl | rfl <;> decide
  have ok : code.cyc a (code.conv (M.L x y)) (M.L x y) = true := by
    rw [xy]
    rcases blue with rfl | rfl <;> rcases ha with rfl | rfl <;> decide
  obtain ⟨z,h,k⟩ := M.wit x y a _ hlt (sound.lawful.conv_lt (M.lt x y)) ok
  exact ⟨z,h,by rw [M.L_conv sound.lawful z y,k,sound.lawful.conv_conv (M.lt x y),xy]⟩

variable {L H W : X → Prop} (cover : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b)

include blue cover cut in
private theorem across {x y : X} (hx : H x) (ly : L y) (r : Red (M.L x y)) :
    ∃ p, W p ∧ M.L x p = b ∧ M.L p y = b := by
  obtain ⟨p,xp,py⟩ := middle M blue r
  refine ⟨p,?_,xp,py⟩
  rcases cover p with l | h | w
  · exact (cut x p hx l xp).elim
  · exact (cut p y h ly py).elim
  · exact w

include blue cover cut in
/-- Only two kinds of red neighbours of y in W can obstruct the argument.
They precede x or have the same red sign as z at x. -/
theorem sandwichAt {x y z : X} (lx : L x) (xy : M.L x y = b)
    {a : ℕ} (ra : Red a) (missing : ∀ t, L t → M.L x t ≠ a)
    (xz : M.L x z = a) (yz : M.L y z = b)
    (before : ∀ t, W t → M.L t x = b → ¬ Red (M.L t y))
    (matching : ∀ t, W t → M.L x t = a → ¬ Red (M.L t y)) :
    W z ∧ ∃ p, W p ∧ M.L p x = b ∧ Red (M.L z p) := by
  have rz := reverseRed M (x := x) (y := z) (xz.symm ▸ ra)
  have wz : W z := by
    rcases cover z with l | h | w
    · exact (missing z l xz).elim
    · obtain ⟨p,wp,zp,px⟩ := across M blue cover cut h lx rz
      exact (before p wp px (diagonal M blue px xy yz zp)).elim
    · exact w
  obtain ⟨t,zt,tx⟩ := middle M blue rz
  have ty := diagonal M blue tx xy yz zt
  have lt : L t := by
    rcases cover t with l | h | w
    · exact l
    · exact (cut t x h lx tx).elim
    · exact (before t w tx ty).elim
  -- Match the two red signs of z at x and t at y. The new point must lie in H.
  have legal : code.cyc a (M.L t y) (M.L x y) = true := by
    rw [xy]
    rcases blue with rfl | rfl <;> rcases ra with rfl | rfl <;>
      rcases ty with h | h <;> rw [h] <;> decide
  obtain ⟨u,xu,uy⟩ := M.wit x y a (M.L t y) (by unfold Red at ra; change a < 5; omega)
    (M.lt _ _) legal
  have hu : H u := by
    rcases cover u with l | h | w
    · exact (missing u l xu).elim
    · exact h
    · exact (matching u w xu (uy.symm ▸ ty)).elim
  have tu : M.L t u = b := by
    have nr := sameRed M ty uy.symm
    have bound := M.lt t u
    change M.L t u < 5 at bound
    have ne : M.L t u ≠ 0 := fun e ↦ missing u ((M.eq_zero_iff t u).mp e ▸ lt) xu
    have back := cut u t hu lt
    rw [M.L_conv sound.lawful t u] at back
    unfold Red at nr
    have : M.L t u = 3 ∨ M.L t u = 4 := by omega
    rcases blue with rfl | rfl <;> rcases this with h | h <;> rw [h] at back ⊢ <;>
      contradiction
  have zx := M.L_conv sound.lawful x z
  have ux := M.L_conv sound.lawful x u
  rw [xz] at zx
  rw [xu] at ux
  have zu := step M blue zt tu (sameRed M rz (zx.trans ux.symm))
  obtain ⟨p,wp,up,px⟩ := across M blue cover cut hu lx (by rw [ux,← zx]; exact rz)
  refine ⟨wz,p,wp,px,?_⟩
  by_contra nr
  have zp := step M blue zu up nr
  exact before p wp px (diagonal M blue px xy yz zp)

include blue cover cut in
/-- If y has no red neighbour in W and x in the lower block precedes y,
every later z with the missing red sign at x must end a red edge in W
whose other endpoint precedes x. -/
theorem sandwich {x y z : X} (lx : L x) (_wy : W y)
    (isolated : ∀ t, W t → ¬ Red (M.L t y)) (xy : M.L x y = b)
    {a : ℕ} (ra : Red a) (missing : ∀ t, L t → M.L x t ≠ a)
    (xz : M.L x z = a) (yz : M.L y z = b) :
    W z ∧ ∃ p, W p ∧ M.L p x = b ∧ Red (M.L z p) := by
  exact sandwichAt M blue cover cut lx xy ra missing xz yz
    (fun t wt _ ↦ isolated t wt) (fun t wt _ ↦ isolated t wt)

include blue cover cut in
private theorem noExit (block : Block M L) (ind : Independent M W)
    (x y : X) (lx : L x) (wy : W y) (xy : M.L x y = b) : False := by
  obtain ⟨a,ra,missing⟩ := block x lx
  obtain ⟨z,xz,yz⟩ := mixed M blue xy ra
  obtain ⟨wz,p,wp,_,r⟩ := sandwich M blue cover cut lx wy
    (fun t wt ↦ ind t y wt wy) xy ra missing xz yz
  exact ind z p wz wp r

include blue in
theorem flip {x y : X} (h : M.L x y = b) : M.L y x = 7 - b := by
  rw [M.L_conv sound.lawful x y,h]
  rcases blue with rfl | rfl <;> decide

include blue cover cut in
private theorem emptyHigh (low : Block M L) (high : Block M H) (ind : Independent M W)
    (y : X) (hy : H y) : False := by
  have dual : 7 - b = 3 ∨ 7 - b = 4 := by omega
  have rev : ∀ x y, M.L x y = 7 - b → M.L y x = b := by
    intro x y h
    simpa [show 7 - (7 - b) = b by omega] using flip M dual h
  have back : ∀ x y, L x → H y → M.L x y ≠ 7 - b :=
    fun x y l h e ↦ cut y x h l (rev x y e)
  have swap : ∀ x, H x ∨ L x ∨ W x := fun x ↦ (cover x).elim
    (fun l ↦ Or.inr (.inl l)) (fun p ↦ p.imp_right Or.inr)
  -- The blue past of y lies in L. A predecessor in H would have two
  -- same-sign red neighbours on opposite sides of y, in L and W.
  have past (x : X) (xy : M.L x y = b) : L x := by
    rcases cover x with l | h | w
    · exact l
    · obtain ⟨a,ra,missing⟩ := high x h
      obtain ⟨v,xv,yv⟩ := mixed M blue xy ra
      have wv : W v := (cover v).resolve_left (fun lv ↦ cut y v hy lv yv)
        |>.resolve_left (fun hv ↦ missing v hv xv)
      have ok : code.cyc a b (M.L x y) = true := by
        rw [xy]
        rcases blue with rfl | rfl <;> rcases ra with rfl | rfl <;> decide
      obtain ⟨u,xu,uy⟩ := M.wit x y a b (by unfold Red at ra; change a < 5; omega)
        (by change b < 5; omega) ok
      have lu : L u := by
        rcases cover u with l | h | w
        · exact l
        · exact (missing u h xu).elim
        · exact (noExit M dual swap back high ind y u hy w (flip M blue uy)).elim
      have eq : M.L u x = M.L v x := by
        rw [M.L_conv sound.lawful x u,M.L_conv sound.lawful x v,xu,xv]
      have uv := step M blue uy yv (sameRed M (reverseRed M (xu.symm ▸ ra)) eq)
      exact (noExit M blue cover cut low ind u v lu wv uv).elim
    · exact (noExit M dual swap back high ind y x hy w (flip M blue xy)).elim
  -- Every point of the blue past has both red directions inside that past.
  obtain ⟨x,xy,_⟩ := M.wit y y (7 - b) b (by change 7 - b < 5; omega)
    (by change b < 5; omega) (by rw [M.L_self]; rcases blue with rfl | rfl <;> decide)
  have lx := past x (rev _ _ xy)
  obtain ⟨a,ra,missing⟩ := low x lx
  have ok : code.cyc a b (M.L x y) = true := by
    rw [rev _ _ xy]
    rcases blue with rfl | rfl <;> rcases ra with rfl | rfl <;> decide
  obtain ⟨u,xu,uy⟩ := M.wit x y a b (by unfold Red at ra; change a < 5; omega)
    (by change b < 5; omega) ok
  exact missing u (past u uy) xu

include cover in
/-- A set separating two blocks in the forward blue direction contains a red pair. -/
theorem separator [Nonempty X] (low : Block M L) (high : Block M H)
    (sep : ∀ x y, H x → L y → M.L x y ≠ 3) : ∃ x y, W x ∧ W y ∧ Red (M.L x y) := by
  by_contra! no
  have ind : Independent M W := fun x y hx hy ↦ no x y hx hy
  have swap : ∀ x, H x ∨ L x ∨ W x := fun x ↦ (cover x).elim
    (fun l ↦ Or.inr (.inl l)) (fun p ↦ p.imp_right Or.inr)
  have back : ∀ x y, L x → H y → M.L x y ≠ 4 :=
    fun x y l h e ↦ sep y x h l (flip M (Or.inr rfl) e)
  have allW (x : X) : W x := by
    rcases cover x with l | h | w
    · exact (emptyHigh M (Or.inr rfl) swap back high low ind x l).elim
    · exact (emptyHigh M (Or.inl rfl) cover sep low high ind x h).elim
    · exact w
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,xy,_⟩ := M.wit x x 1 2 (by decide) (by decide) (by rw [M.L_self]; decide)
  exact ind x y (allW x) (allW y) (Or.inl xy)

end RACatalog.S0N2.RA79
