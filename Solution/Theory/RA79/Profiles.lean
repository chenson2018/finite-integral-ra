/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Extremes

/-!
# Three families of colour profiles of the extreme sets of 79₈₃

A pair (i,j) in the profile records a pure point of colour i targeting j.
The corresponding opposite class is mixed and has colour j.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Cut

open Cslib.RelationAlgebra

private abbrev C := Fin 3
private abbrev Mask := Fin 64
private abbrev Relation := Fin 3 → Fin 3 → Prop

private abbrev bit (a : Mask) (i j : C) : Prop :=
  i ≠ j ∧ a.val.testBit (2*i.val + if j < i then j.val else j.val-1) = true

private abbrev sep (a b : Relation) := ∀ i j k, a i j → ¬ b k i
private abbrev contact (a b : Relation) :=
  ∀ x : C, (∃ i, a i x) ∨ ∃ i j, b i j ∧ j ≠ x
private abbrev shift (a b : Relation) :=
  ∀ i j t, a i j → t ≠ i → t ≠ j → (∃ r, a r i) ∨ b i t

/-- The first case has every target on one side. In the other two cases
the whole profile is determined up to a permutation of the colours. -/
abbrev shapes (a b : Fin 3 → Fin 3 → Prop) :=
  ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (
    ((∀ y, ∃ x, a x y) ∧
      (∀ x y, ¬ b x y)) ∨
    ((∀ x y, a x y ↔ (x = j ∧ y = i)) ∧
      (∀ x y, b x y ↔ (x = k ∧ y = i) ∨ (x = j ∧ y = k))) ∨
    ((∀ x y, a x y ↔ (x = j ∧ (y = i ∨ y = k))) ∧
      (∀ x y, b x y ↔ (x = j ∧ (y = i ∨ y = k)))))
set_option synthInstance.maxSize 10000 in
set_option maxHeartbeats 5000000 in
-- Check all 4096 pairs of six-bit profiles in the kernel.
private theorem check : ∀ a b : Mask, sep (bit a) (bit b) → sep (bit b) (bit a) →
    contact (bit a) (bit b) → contact (bit b) (bit a) →
    shift (bit a) (bit b) → shift (bit b) (bit a) →
    shapes (bit a) (bit b) ∨ shapes (bit b) (bit a) := by
  decide +kernel

set_option synthInstance.maxSize 10000 in
private theorem encode (a : Relation) (irr : ∀ i, ¬ a i i) : ∃ m, bit m = a := by
  have pack : ∀ p q r s t u : Bool, ∃ m : Mask,
      (bit m 0 1 ↔ p) ∧ (bit m 0 2 ↔ q) ∧ (bit m 1 0 ↔ r) ∧
      (bit m 1 2 ↔ s) ∧ (bit m 2 0 ↔ t) ∧ (bit m 2 1 ↔ u) := by decide +kernel
  classical
  obtain ⟨m,p,q,r,s,t,u⟩ := pack (decide (a 0 1)) (decide (a 0 2)) (decide (a 1 0))
    (decide (a 1 2)) (decide (a 2 0)) (decide (a 2 1))
  simp only [decide_eq_true_eq] at p q r s t u
  refine ⟨m,?_⟩
  funext i j
  apply propext
  have diag (v : C) : bit m v v ↔ a v v := iff_of_false (fun h ↦ h.1 rfl) (irr v)
  have tr : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  rcases tr i with rfl | rfl | rfl <;> rcases tr j with rfl | rfl | rfl <;>
    first | assumption | apply diag

/-- The finite classification depends only on the two profile relations.
This form also applies when a single point is excluded from the colouring. -/
theorem profileShapes (p : Bool → Fin 3 → Fin 3 → Prop)
    (irr : ∀ u i, ¬ p u i i)
    (separate : ∀ u i j t, p u i j → ¬ p (!u) t i)
    (contacts : ∀ u x, (∃ i, p u i x) ∨ ∃ i j, p (!u) i j ∧ j ≠ x)
    (shifts : ∀ u i j t, p u i j → t ≠ i → t ≠ j → (∃ r, p u r i) ∨ p (!u) i t) :
    shapes (p false) (p true) ∨ shapes (p true) (p false) := by
  obtain ⟨a,ha⟩ := encode _ (irr false)
  obtain ⟨b,hb⟩ := encode _ (irr true)
  have t := check a b
  rw [ha,hb] at t
  exact t (separate false) (separate true) (contacts false) (contacts true)
    (shifts false) (shifts true)

variable {X : Type*} {M : code.Rep X} {k : X → Fin 3} (c : Cut M k)

abbrev Side (u : Bool) (x : X) := Extreme M c.G (if u then 3 else 4) x

def profile (u : Bool) (i j : Fin 3) :=
  ∃ x, c.Side u x ∧ k x = i ∧ Pure M k c.F x j

private theorem chooseSide (u : Bool) (x : X) :
    ∃ y, M.L x y = 1 ∧ c.Side u y :=
  extreme M (.inl rfl) (by cases u <;> simp) x c.G

theorem link {u : Bool} {x y} (sx : c.Side u x) (sy : c.Side (!u) y) :
    Red (M.L x y) ↔ (Mixed M k c.F y ∧ Pure M k c.F x (k y)) ∨
      (Mixed M k c.F x ∧ Pure M k c.F y (k x)) := by
  cases u
  · exact c.cross sx sy
  · rw [show Red (M.L x y) ↔ Red (M.L y x) from ⟨reverseRed M,reverseRed M⟩,or_comm]
    exact c.cross sy sx

theorem pureLink {u : Bool} {x y i} (sx : c.Side u x) (sy : c.Side (!u) y)
    (p : Pure M k c.F x i) : Red (M.L x y) ↔ k y = i := by
  cases u
  · exact c.lowCross sx p sy
  · exact (Iff.intro (reverseRed M) (reverseRed M)).trans (c.highCross sx p sy)

private theorem separate (u : Bool) : sep (c.profile u) (c.profile (!u)) := by
  rintro i j t ⟨x,sx,hx,p⟩ ⟨y,sy,_,q⟩
  have r := (c.pureLink sy (by simpa using sx) q).mpr hx
  rcases (c.link sx sy).mp (reverseRed M r) with a | b
  · exact exclusive M q a.1
  · exact exclusive M p b.1

variable (proper : ProperThree M k)
include proper

theorem irreflexive (u : Bool) (i : Fin 3) : ¬ c.profile u i i := by
  rintro ⟨x,_,hx,p⟩
  obtain ⟨y,hy,e⟩ := c.full i
  exact proper _ _ ((p y hy).mpr e) (e.trans hx.symm)

-- Take a new cut containing y, then restrict the pure endpoint of a red
-- crossing back to the original test.
private theorem atPoint (u : Bool) (y : X) :
    ∃ z, c.Side u z ∧ M.L y z = 1 ∧
      (c.profile u (k z) (k y) ∨ ∃ r, c.profile (!u) r (k z)) := by
  classical
  have : Nonempty X := ⟨y⟩
  obtain ⟨d,sub⟩ := cutExists M proper (insert y c.G)
  obtain ⟨z,yz,sz⟩ := d.chooseSide u y
  obtain ⟨w,zw,sw⟩ := d.chooseSide (!u) z
  have cg : c.G ⊆ d.F := (Finset.subset_insert _ _).trans sub
  have down {v x} (s : d.Side v x) : c.Side v x := fun a e ↦ s a (d.sub (cg e))
  refine ⟨z,down sz,yz,?_⟩
  rcases (d.link sz sw).mp (.inl zw) with ⟨_,p⟩ | ⟨_,p⟩
  · have eq := (p y (sub (Finset.mem_insert_self _ _))).mp (.inl yz)
    exact .inl ⟨z,down sz,rfl,by rw [eq]; exact fun a e ↦ p a (cg (c.sub e))⟩
  · exact .inr ⟨_,w,down sw,rfl,fun a e ↦ p a (cg (c.sub e))⟩

private theorem contacts (u : Bool) : contact (c.profile u) (c.profile (!u)) := by
  intro i
  obtain ⟨x,_,hx⟩ := c.full i
  obtain ⟨z,_,xz,d⟩ := c.atPoint proper u x
  rw [← hx]
  exact d.imp (fun a ↦ ⟨_,a⟩) fun ⟨_,a⟩ ↦ ⟨_,_,a,(proper _ _ (.inl xz)).symm⟩

-- If x of colour i is pure towards j, take a red neighbour y in the
-- third colour t. A point z on the opposite side with y → z and y → x
-- cannot be red to x. Thus it has colour i, and if pure it targets t.
private theorem shifts (u : Bool) : shift (c.profile u) (c.profile (!u)) := by
  rintro i j t ⟨x,sx,hx,p⟩ ti tj
  obtain ⟨y,hy,xy⟩ := signedContact M proper x (show k x ≠ t by rw [hx]; exact ti.symm) (.inr rfl)
  have yx : M.L y x = 1 := by rw [M.L_conv sound.lawful x y,xy]; rfl
  obtain ⟨z,sz,yz,d⟩ := c.atPoint proper (!u) y
  have nj : k z ≠ j := fun e ↦ comparable M (.inl rfl) yx yz ((c.pureLink sx sz p).mpr e)
  have nt : k z ≠ t := fun e ↦ proper _ _ (.inl yz) (hy.trans e.symm)
  have eq : k z = i := by
    have ij : i ≠ j := by
      rintro rfl
      exact c.irreflexive proper u i ⟨x,sx,hx,p⟩
    omega
  rw [eq,hy,Bool.not_not] at d
  exact d.symm

/-- Up to switching the two ends and permuting the colours, only three kinds
of profiles are possible. -/
theorem classification :
    shapes (c.profile false) (c.profile true) ∨ shapes (c.profile true) (c.profile false) := by
  exact profileShapes c.profile (c.irreflexive proper) c.separate (c.contacts proper)
    (c.shifts proper)

end RACatalog.S0N2.RA79.Cut
