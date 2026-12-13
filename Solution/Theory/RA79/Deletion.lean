/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Recurrence
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset
/-!
# Ordered sums outside a block in 79₈₃

The index `i` is defined on all points, but used only outside the deleted block.
A role is the red direction absent in the block. Reversal of either colour
is handled by varying its numerical label.
-/
@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion
open Filter
variable {X I : Type*} [LinearOrder I] {M : code.Rep X} {a b d : ℕ} {x y z : X}

abbrev Blue (b : ℕ) := b = 3 ∨ b = 4

theorem br (h : Blue b) : Blue (7-b) := by unfold Blue at *; omega
theorem rr (h : Red d) : Red (3-d) := by unfold Red at *; omega
theorem bd (h : Blue b) : 7-(7-b) = b := by unfold Blue at *; omega
theorem rd (h : Red d) : 3-(3-d) = d := by unfold Red at *; omega
theorem rb (h : Red d) (k : Blue b) : d ≠ b := by unfold Blue at *; unfold Red at *; omega

theorem rev (r : Red d) (e : M.L x y = d) : M.L y x = 3-d := by
  rw [M.L_conv sound.lawful x y,e]
  rcases r with rfl|rfl <;> rfl

theorem cyc (r : Red d) (e : M.L x y = d)
    (p : Red (M.L x z)) (q : Red (M.L y z)) :
    M.L x z = 3-d ∧ M.L y z = d := by
  have t := M.cyc x z y
  rcases r with rfl|rfl <;> rcases p with f|f <;> rcases q with g|g <;>
    rw [e,f,g] at t <;> first | contradiction | exact ⟨f,g⟩

theorem tri (k : Blue b) (p : M.L x y = b) (q : M.L y z = b) (s : M.L z x = b) :
    False := by
  have t := M.cyc x z y
  rw [p,q,flip M k s] at t
  rcases k with rfl | rfl <;> contradiction

theorem both (r : Red d) (s : Red a) (n : x ≠ y) (p : ¬ Red (M.L x y)) :
    ∃ z, M.L x z = d ∧ M.L y z = a := by
  have nz := mt (M.eq_zero_iff x y).mp n
  have lt : M.L x y < 5 := M.lt _ _
  have c : Blue (M.L x y) := by unfold Red at p; unfold Blue; omega
  have dl : d < code.k := by rcases r with rfl|rfl <;> decide
  have al : a < code.k := by rcases s with rfl|rfl <;> decide
  obtain ⟨z,xz,zy⟩ := M.wit x y d (code.conv a) dl (sound.lawful.conv_lt al)
    (by rcases r with rfl|rfl <;> rcases s with rfl|rfl <;>
        rcases c with e|e <;> rw [e] <;> decide)
  exact ⟨z,xz,by rw [M.L_conv sound.lawful z y,zy,sound.lawful.conv_conv al]⟩

theorem complete (r : Red d) (e : M.L x y = d) :
    ∃ z, M.L y z = d ∧ M.L z x = d := by
  have dl : d < code.k := by rcases r with rfl|rfl <;> decide
  exact M.wit y x d d dl dl (by rw [rev r e]; rcases r with rfl|rfl <;> decide)

def Before (b : ℕ) (i j : I) := (b = 3 ∧ i < j) ∨ (b = 4 ∧ j < i)

variable {i j l : I}
theorem Before.back (h : Before b i j) : Before (7-b) j i := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inr ⟨rfl,h⟩
  · exact .inl ⟨rfl,h⟩
theorem Before.trans (h : Before b i j) (k : Before b j l) : Before b i l := by
  unfold Before at *
  grind

structure Sum (M : code.Rep X) (I : Type*) [LinearOrder I] where
  A : X → Prop
  role : X → ℕ
  roleRed : ∀ x, Red (role x)
  miss : ∀ {x y}, A x → A y → M.L x y ≠ role x
  i : X → I
  cross : ∀ {x y}, ¬ A x → ¬ A y → i x < i y → M.L x y = 3
  far : ∀ (j : I) {b}, Blue b → ∃ x y z, ¬ A x ∧ ¬ A y ∧ ¬ A z ∧
    Before b j (i x) ∧ M.L x y = 1 ∧ M.L y z = 1

namespace Sum
variable (S : Sum M I)

def Active (x : X) := ¬ S.A x ∧ ∃ y, ¬ S.A y ∧ Red (M.L x y)
def Has (x : X) (d : ℕ) := S.A x ∧ S.role x = d

theorem Has.red {S : Sum M I} (h : S.Has x d) : Red d := h.2 ▸ S.roleRed _
theorem Has.out {S : Sum M I} (h : S.Has x d) (e : M.L x y = d) : ¬ S.A y :=
  fun u ↦ S.miss h.1 u (e.trans h.2.symm)

theorem roles (u : S.A x) (v : S.A y) (r : Red (M.L x y)) :
    S.role x = 3 - M.L x y ∧ S.role y = M.L x y := by
  have a := S.miss u v
  have c := S.miss v u
  rw [rev r rfl] at c
  have p := S.roleRed x
  have q := S.roleRed y
  unfold Red at *
  omega

theorem ordered (u : ¬ S.A x) (v : ¬ S.A y) (p : Before b (S.i x) (S.i y)) :
    M.L x y = b := by
  rcases p with ⟨rfl,p⟩|⟨rfl,p⟩
  · exact S.cross u v p
  · exact flip M (.inl rfl) (S.cross v u p)

theorem same (u : ¬ S.A x) (v : ¬ S.A y) (p : Red (M.L x y)) : S.i x = S.i y := by
  rcases lt_trichotomy (S.i x) (S.i y) with f|f|f
  · exact (rb p (.inl rfl) (S.cross u v f)).elim
  · exact f
  · exact (rb (reverseRed M p) (.inl rfl) (S.cross v u f)).elim

theorem shift (u : ¬ S.A x) (v : ¬ S.A y) (p : M.L x y = b) (k : Blue b)
    (h : Before b j (S.i x)) : Before b j (S.i y) := by
  by_contra n
  have t : Before b (S.i y) (S.i x) := by unfold Before at *; grind
  have e := S.ordered v u t
  rw [flip M k p] at e
  unfold Blue at k
  omega

theorem outs (u : S.Has x d) (v : ¬ S.A y) (p : ¬ Red (M.L x y)) (s : Red a) :
    ∃ z, ¬ S.A z ∧ M.L x z = d ∧ M.L y z = a := by
  obtain ⟨z,xz,yz⟩ := both u.red s (show x ≠ y from fun e ↦ v (e ▸ u.1)) p
  exact ⟨z,u.out xz,xz,yz⟩

theorem edge (u : S.A x) (v : ¬ S.A y) :
    ∃ z, ¬ S.A z ∧ S.i z = S.i y ∧ Red (M.L x z) := by
  by_cases r : Red (M.L x y)
  · exact ⟨y,v,rfl,r⟩
  obtain ⟨z,o,f,g⟩ := S.outs (d := S.role x) ⟨u,rfl⟩ v r (.inl rfl)
  exact ⟨z,o,S.same o v (reverseRed M (.inl g)),f.symm ▸ S.roleRed x⟩

theorem ray (j : I) (k : Blue b) :
    ∃ x y z, ¬ S.A x ∧ ¬ S.A y ∧ ¬ S.A z ∧ Before b j (S.i x) ∧
      Before b j (S.i y) ∧ Before b j (S.i z) ∧ M.L x y = 1 ∧ M.L y z = 1 := by
  obtain ⟨x,y,z,u,v,w,p,f,g⟩ := S.far j k
  exact ⟨x,y,z,u,v,w,p,S.same u v (.inl f) ▸ p,
    S.same v w (.inl g) ▸ S.same u v (.inl f) ▸ p,f,g⟩

end Sum
end RACatalog.S0N2.RA79.Deletion
