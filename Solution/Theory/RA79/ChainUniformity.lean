/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TriangleTypes
public import Solution.Theory.RA79.IntervalContacts
public import Solution.Theory.RA79.DeletionLimits

/-!
# Three fourth-point patterns over blue chains

A red path above two ordered points gives the two outer patterns by
blue reversal. The gap in a signed neighbourhood gives the middle one.
Together they contradict the omission forced by uniform extensions.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion
variable {X : Type*} (M : code.Rep X) [Nonempty X] {b : ℕ}

/-- A directed red path with common blue predecessors arbitrarily
low in a prescribed signed neighbourhood. -/
theorem pathBeyond {d : ℕ} (k : Blue b) (x : X) (r : Red d) :
    ∃ u v w, M.L u v = 1 ∧ M.L v w = 1 ∧
      ∀ F : Finset X, ∃ p, M.L x p = d ∧ Extreme M F (7 - b) p ∧
        M.L p u = b ∧ M.L p v = b ∧ M.L p w = b := by
  classical
  obtain ⟨A,_,ba,_,_,sample⟩ := twoAbove M (br k) x r
  have n : ¬ Block M (fun y ↦ ¬ A y) :=
    noCofiniteCover M ∅ (fun y _ ↦ Classical.em (A y)) ba
  unfold Block at n
  push Not at n
  obtain ⟨v,nv,adj⟩ := n
  obtain ⟨u,nu,vu⟩ := adj 2 (.inr rfl)
  obtain ⟨w,nw,vw⟩ := adj 1 (.inl rfl)
  refine ⟨u,v,w,rev (.inr rfl) vu,vw,fun F ↦ ?_⟩
  obtain ⟨p,_,xp,low,_,_,agree⟩ := sample (insert u (insert v (insert w F)))
  have below (t) (nt : ¬ A t) (m : t ∈ insert u (insert v (insert w F))) : M.L p t = b :=
    (flip M (br k) ((low t m).resolve_left fun e ↦ nt ((agree t m).1.mp e))).trans (bd k)
  exact ⟨p,xp,fun t m ↦ low t (by simp [m]),below u nu (by simp),
    below v nv (by simp),below w nw (by simp)⟩

theorem outerExtension {d : ℕ} (r : Red d) (k : Blue b) :
    ∃ x y z p, M.L x y = b ∧ M.L x z = b ∧ M.L y z = b ∧
      M.L x p = d ∧ M.L y p = b ∧ M.L p z = b := by
  classical
  obtain ⟨t⟩ := ‹Nonempty X›
  obtain ⟨u,z,v,e,f,pick⟩ := pathBeyond M k t r
  obtain ⟨p,tp,_,pu,pz,pv⟩ := pick ∅
  obtain ⟨y,ty,lo,yu,yz,yv⟩ := pick {p}
  have yp := (flip M (br k) ((lo p (by simp)).resolve_left (comparable M r tp ty))).trans (bd k)
  have ne : p ≠ y := fun h ↦ by rw [h,M.L_self] at yp; unfold Blue at k; omega
  obtain ⟨x,px,yx⟩ := bracket M (rr r) (br k) ne
  have xp := (rev (rr r) px).trans (rd r)
  have xy := (flip M (br k) yx).trans (bd k)
  by_cases n : Red (M.L x z)
  · by_cases m : Red (M.L x u)
    · have l : ¬ Red (M.L x v) := fun r ↦
        Sum.noPath e f (reverseRed M m) (reverseRed M n) (reverseRed M r)
      exact ⟨x,y,v,p,xy,step M k xy yv l,yv,xp,yp,pv⟩
    exact ⟨x,y,u,p,xy,step M k xy yu m,yu,xp,yp,pu⟩
  exact ⟨x,y,z,p,xy,step M k xy yz n,yz,xp,yp,pz⟩

theorem innerExtension {d : ℕ} (r : Red d) :
    ∃ x y z p, M.L x y = 3 ∧ M.L x z = 3 ∧ M.L y z = 3 ∧
      M.L x p = 3 ∧ M.L y p = d ∧ M.L p z = 3 := by
  obtain ⟨t⟩ := ‹Nonempty X›
  obtain ⟨x,y,z,p,_,_,_,xy,yz,xz,xp,pz,h⟩ := intervalEdge M t r
  by_cases a : M.L p y = d
  · exact ⟨x,p,z,y,xp,xz,pz,xy,a,yz⟩
  exact ⟨x,y,z,p,xy,xz,yz,xp,(rev h rfl).trans (by unfold Red at *; omega),pz⟩

theorem noChainTransfer : ¬ Transfers M 3 3 3 := by
  intro c
  rcases uniformOmission M c with miss|miss|miss
  · obtain ⟨x,y,z,p,a,i,j,e,f,g⟩ := outerExtension M (.inl rfl) (.inl rfl)
    exact miss x y z p a i j e f g
  · obtain ⟨x,y,z,p,a,i,j,e,f,g⟩ := innerExtension M (.inl rfl)
    exact miss y x z p a j i f e g
  obtain ⟨x,y,z,p,a,i,j,e,f,g⟩ := outerExtension M (.inl rfl) (.inr rfl)
  exact miss x z y p (flip M (.inr rfl) i) (flip M (.inr rfl) a) (flip M (.inr rfl) j)
    e (flip M (.inr rfl) g) (flip M (.inr rfl) f)

end RACatalog.S0N2.RA79
