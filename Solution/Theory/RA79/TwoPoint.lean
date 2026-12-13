/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution.Theory.RA79.Cones

/-!
# Red pair transitivity and colours in 79₈₃

An edge between two midpoints in one direction forces all midpoints
in the other direction into a single signed red neighbourhood. Thus
under transitivity on directed red edges, one fixed direction always
has independent midpoints. This gives three colours on each blue cone
and five globally.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- Label-preserving self-maps can move any directed red edge to any other. -/
def RedTransitive :=
  ∀ x y u v, M.L x y = 1 → M.L u v = 1 →
    ∃ f : X → X, f x = u ∧ f y = v ∧ ∀ i j, M.L (f i) (f j) = M.L i j

/-- Every pair of the indicated sign has independent blue midpoints. -/
def ThinDirection (a : ℕ) :=
  ∀ x y, M.L x y = a → Independent M (fun p ↦ M.L x p = 3 ∧ M.L p y = 3)

theorem RedTransitive.direction (t : RedTransitive M) :
    ThinDirection M 1 ∨ ThinDirection M 2 := by
  by_cases h : ThinDirection M 1
  · exact .inl h
  unfold ThinDirection Independent at h
  push Not at h
  obtain ⟨x,y,xy,p,q,⟨xp,py⟩,⟨xq,qy⟩,pq⟩ := h
  right
  intro u v uv
  have vu : M.L v u = 1 := by rw [M.L_conv sound.lawful u v,uv]; rfl
  obtain ⟨f,fx,fy,map⟩ := t x y v u xy vu
  have touch (z w : X) (xz : M.L x z = 3) (zy : M.L z y = 3)
      (uw : M.L u w = 3) (wv : M.L w v = 3) : Red (M.L (f z) w) :=
    diagonal M (.inl rfl) (by rw [← fy,map,zy]) uw wv (by rw [← fx,map,xz])
  have sign (w : X) (uw : M.L u w = 3) (wv : M.L w v = 3) :
      M.L (f p) w = M.L q p := by
    have a := touch p w xp py uw wv
    have b := touch q w xq qy uw wv
    have n : M.L (f p) w ≠ M.L p q := fun e ↦
      comparable M a rfl (by rw [map,e]) (reverseRed M b)
    rw [M.L_conv sound.lawful p q]
    rcases pq with e|e <;> rw [e] <;> unfold Red at a <;> simp only [e] at n <;>
      first | exact a.resolve_left n | exact a.resolve_right n
  intro s r hs hr
  exact comparable M (reverseRed M pq) (sign s hs.1 hs.2) (sign r hr.1 hr.2)

theorem ThinDirection.three {a b : ℕ} (thin : ThinDirection M a) (ra : Red a)
    (blue : b = 3 ∨ b = 4) (x : X) :
    ColoursOn M (fun y ↦ M.L x y = b) 3 := by
  classical
  let d := if b = 3 then a else 3-a
  have rd : Red d := by unfold d Red; unfold Red at ra; split <;> omega
  obtain ⟨A,_,ba,_,_,sample⟩ := twoAbove M blue x rd
  have ind : Independent M (fun y ↦ M.L x y = b ∧ ¬ A y) := by
    rintro y z ⟨xy,ny⟩ ⟨xz,nz⟩
    obtain ⟨h,_,xh,hi,_,_,agree⟩ := sample {y,z}
    have yh := (hi y (by simp)).resolve_left fun e ↦ ny ((agree y (by simp)).1.mp e)
    have zh := (hi z (by simp)).resolve_left fun e ↦ nz ((agree z (by simp)).1.mp e)
    rcases blue with rfl | rfl
    · exact thin x h xh y z ⟨xy,yh⟩ ⟨xz,zh⟩
    have hx : M.L h x = a := by
      rw [M.L_conv sound.lawful x h,xh]
      unfold d
      rcases ra with rfl|rfl <;> rfl
    exact thin h x hx y z ⟨flip M (.inr rfl) yh,flip M (.inr rfl) xy⟩
      ⟨flip M (.inr rfl) zh,flip M (.inr rfl) xz⟩
  obtain ⟨c,hc⟩ := splitBlock M ba
  let f (y) : Fin 3 := if A y then ⟨(c y).val,by omega⟩ else 2
  refine ⟨f,fun y z xy xz r eq ↦ ?_⟩
  have e := congrArg Fin.val eq
  unfold f at e
  split_ifs at e with ay az az
  · exact hc y z ay az r (Fin.ext e)
  · change (c y).val = 2 at e; omega
  · change 2 = (c z).val at e; omega
  exact ind y z ⟨xy,ay⟩ ⟨xz,az⟩ r

theorem RedTransitive.five [Nonempty X] (t : RedTransitive M) : Colourable M 5 := by
  by_contra n
  obtain ⟨F,test⟩ := fourAtExtremes M
    ⟨six M,finitePalette M 5 fun k r ↦ n ⟨k,r⟩⟩
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨x,_,lo⟩ := extreme M (.inl rfl) (.inr rfl) p F
  have three : ColoursOn M (fun y ↦ M.L x y = 3) 3 := by
    rcases RedTransitive.direction M t with h|h
    · exact ThinDirection.three M h (.inl rfl) (.inl rfl) x
    exact ThinDirection.three M h (.inr rfl) (.inl rfl) x
  obtain ⟨k,rule⟩ := three
  obtain ⟨y,_,z,_,xy,xz,r,e⟩ := test 3 (.inl rfl) x lo k
  exact rule y z xy xz r e

/-- In a six-chromatic network, even directed red edges split into
distinct orbits under label-preserving automorphisms. -/
theorem catalogRedPairs [Nonempty X] {N : AtomicNetwork ra79 X} (sat : N.Saturated) :
    let R := sound.repOfNetwork sat
    ExactPalette R 6 → ¬ RedTransitive R := by
  intro R six t
  obtain ⟨F,test⟩ := six.2
  obtain ⟨k,h⟩ := RedTransitive.five R t
  obtain ⟨x,_,y,_,r,e⟩ := test k
  exact h x y r e

end RACatalog.S0N2.RA79
