/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Chromatic
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# Restrictions on arrows between independent classes in 79₈₃

The base need not carry a group action. Two disjoint pairs of colours
cannot each omit a red direction in a four-colouring. Mixed red and
blue paths also constrain the arrows at every repeated colour.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X Y : Type*} (M : code.Rep X) {d b : ℕ}

theorem pairedBlock {A B : X → Prop} (a : Independent M A) (b : Independent M B)
    (rd : Red d) (miss : ∀ x y, A x → B y → M.L x y ≠ d) :
    Block M (fun x ↦ A x ∨ B x) := by
  intro x hx
  rcases hx with h | h
  · refine ⟨d,rd,fun y hy ↦ ?_⟩
    rcases hy with t | t
    · exact fun e ↦ a x y h t (e.symm ▸ rd)
    · exact miss x y h t
  · refine ⟨3-d,by unfold Red at rd ⊢; omega,fun y hy e ↦ ?_⟩
    rcases hy with t | t
    · apply miss y x t h
      rw [M.L_conv sound.lawful x y,e]
      rcases rd with rfl | rfl <;> rfl
    · exact b x y h t (by rw [e]; unfold Red at rd ⊢; omega)

/-- Of any two pairs covering all but finitely many points, some pair
has red arrows in both directions. The four sets may overlap. -/
theorem noPairing [Nonempty X] {A B C D : X → Prop} (E : Finset X)
    (cover : ∀ x, x ∉ E → A x ∨ B x ∨ C x ∨ D x)
    (a : Independent M A) (b : Independent M B) (c : Independent M C) (d' : Independent M D)
    {e : ℕ} (rd : Red d) (re : Red e)
    (ab : ∀ x y, A x → B y → M.L x y ≠ d)
    (cd : ∀ x y, C x → D y → M.L x y ≠ e) : False :=
  noCofiniteCover M E (fun x hx ↦ or_assoc.mpr (cover x hx))
    (pairedBlock M a b rd ab) (pairedBlock M c d' re cd)

/-- A path of two d steps and one of two b steps, with prescribed and
distinct intermediate points. Their common chord has only two options. -/
theorem parallelPaths (rd : Red d) (blue : b = 3 ∨ b = 4) {x y : X} (ne : x ≠ y) :
    ∃ p z, M.L p x = d ∧ M.L x z = d ∧ M.L p y = b ∧ M.L y z = b ∧
      (M.L p z = b ∨ M.L z p = d) := by
  obtain ⟨z,xz,yz⟩ := bracket M rd blue ne
  obtain ⟨p,xp,yp⟩ := bracket M (show Red (3-d) by unfold Red at rd ⊢; omega)
    (show 7-b = 3 ∨ 7-b = 4 by omega) ne
  have px : M.L p x = d := by
    rw [M.L_conv sound.lawful x p,xp]
    rcases rd with rfl | rfl <;> rfl
  have py : M.L p y = b := by
    rw [M.L_conv sound.lawful y p,yp]
    rcases blue with rfl | rfl <;> rfl
  refine ⟨p,z,px,xz,py,yz,?_⟩
  by_cases r : Red (M.L p z)
  · right
    have n : M.L p z ≠ d := fun e ↦ comparable M rd px e (xz.symm ▸ rd)
    rw [M.L_conv sound.lawful p z]
    rcases rd with rfl | rfl <;> rcases r with e | e <;>
      first | exact (n e).elim | rw [e]; rfl
  · exact .inl (step M blue py yz r)

def Arrow (k : X → Y) (i j : Y) (d : ℕ) :=
  ∃ x y, k x = i ∧ k y = j ∧ M.L x y = d

theorem colourPaths (k : X → Y) (rd : Red d) (blue : b = 3 ∨ b = 4)
    {x y} (ne : x ≠ y) (eq : k x = k y) :
    ∃ i j, Arrow M k i (k x) d ∧ Arrow M k i (k x) b ∧
      Arrow M k (k x) j d ∧ Arrow M k (k x) j b ∧
      (Arrow M k i j b ∨ Arrow M k j i d) := by
  obtain ⟨p,z,px,xz,py,yz,r⟩ := parallelPaths M rd blue ne
  exact ⟨k p,k z,⟨p,x,rfl,rfl,px⟩,⟨p,y,rfl,eq.symm,py⟩,⟨x,z,rfl,rfl,xz⟩,
    ⟨y,z,eq.symm,rfl,yz⟩,r.imp (fun e ↦ ⟨p,z,rfl,rfl,e⟩) (fun e ↦ ⟨z,p,rfl,rfl,e⟩)⟩

variable [AddCommGroup Y]

/-- A forbidden pattern on the colours 0, a, c, -a, -c where c = 2a
and 2c = -a. Only the colours carry an addition. -/
theorem noPentagon (k : X → Y) {a c : Y} (twice : c + c = -a)
    (all : ∀ t : Y, t = 0 ∨ t = a ∨ t = c ∨ t = -a ∨ t = -c)
    (proper : ∀ {x y}, Red (M.L x y) → k x ≠ k y)
    (rd : Red d) (blue : b = 3 ∨ b = 4)
    (redGap : ∀ {x y}, k y - k x = a → M.L x y ≠ d)
    (gap : ∀ {x y}, k y - k x = -a → M.L x y ≠ b)
    (gap' : ∀ {x y}, k y - k x = -c → M.L x y ≠ b)
    {x y} (ne : x ≠ y) (eq : k x = k y) : False := by
  have mixed {i j} (r : Arrow M k i j d) (f : Arrow M k i j b) : j - i = c := by
    obtain ⟨u,v,hu,hv,e⟩ := r
    obtain ⟨s,t,hs,ht,g⟩ := f
    rcases all (j-i) with z | z | z | z | z
    · exact (proper (x := u) (y := v) (e.symm ▸ rd)
        (hu.trans ((sub_eq_zero.mp z).symm.trans hv.symm))).elim
    · exact (redGap (x := u) (y := v) (by rwa [hu,hv]) e).elim
    · exact z
    · exact (gap (x := s) (y := t) (by rwa [hs,ht]) g).elim
    · exact (gap' (x := s) (y := t) (by rwa [hs,ht]) g).elim
  obtain ⟨i,j,r,s,t,u,v⟩ := colourPaths M k rd blue ne eq
  have ji : j-i = -a := by
    calc
      _ = k x - i + (j - k x) := by abel
      _ = -a := by rw [mixed r s,mixed t u,twice]
  rcases v with ⟨p,q,hp,hq,e⟩ | ⟨p,q,hp,hq,e⟩
  · exact gap (x := p) (y := q) (by rwa [hp,hq]) e
  · exact redGap (x := p) (y := q) (by rw [hp,hq,← neg_sub,ji,neg_neg]) e

end RACatalog.S0N2.RA79
