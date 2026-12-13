/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TwoEnds

/-!
# Cofinal successors in a cut of 79₈₃

For a fixed role, failure of cofinality at one point gives simultaneous
cofinality at all its neighbours of one sign. A lower contact with the
role as its sign determines exactly which role is cofinal.
-/
@[expose] public section

namespace RACatalog.S0N2.RA79.Deletion.Split

variable {X : Type*} {M : code.Rep X} {b d : ℕ} {x y t : X} {S : Split M b}

/-- Successors of a specified role can be chosen high over every finite sample. -/
def CofinalRole (S : Split M b) (x : X) (d : ℕ) :=
  ∀ F : Finset X, ∃ h, S.Role h d ∧ M.L x h = b ∧
    ∀ z ∈ F, Red (M.L z h) ∨ M.L z h = b

theorem Lower.between (l : S.Lower t) : ∃ z, S.C z ∧ M.L z t = b := by
  obtain ⟨a,c,v,e⟩ := l
  obtain ⟨w,m,r⟩ := (infiniteDegree a).nonempty
  obtain ⟨d,k,n⟩ := S.block w m
  have ne : w ≠ t := by
    rintro rfl
    rw [M.L_self] at r
    unfold Red at r
    omega
  obtain ⟨z,f,g⟩ := bracket M k (br S.k) ne
  have h := (flip M (br S.k) g).trans (bd S.k)
  exact ⟨z,((S.cover z).resolve_left fun u ↦ n z u f).resolve_right
    (fun u ↦ tri S.k h e (S.cross v u)),h⟩

theorem Lower.above (l : S.Lower t) (q : S.Role t d) (F : Finset X) :
    ∃ h, S.Role h (3-d) ∧ M.L h t = d ∧ ∀ z ∈ F, Red (M.L z h) ∨ M.L z h = b := by
  classical
  obtain ⟨c,v,e⟩ := l.between
  obtain ⟨h,_,p,_,m,_,a⟩ := lowReturn (S := S.swap) v q.red (insert t F)
  rw [bd S.k] at m
  exact ⟨h,p,a t (by simp) q (flip M S.k e),fun z i ↦ m z (Finset.mem_insert_of_mem i)⟩

theorem contactRoles (u : S.D x) (l : S.Lower t) (p : S.Role t d)
    (e : M.L x t = d) : ¬ S.CofinalRole x d ∧ S.CofinalRole x (3-d) := by
  classical
  constructor
  · intro a
    obtain ⟨h,q,f,m⟩ := a {t}
    have th := (m t (by simp)).resolve_left (p.same q)
    obtain ⟨_,c,v,g⟩ := l
    exact force u q f v g (.inr (flip M S.k th)) e p
  intro F
  obtain ⟨h,q,f,m⟩ := l.above p (insert x F)
  have n := sameRed M (show Red (M.L x t) from e.symm ▸ p.red) (e.trans f.symm)
  exact ⟨h,q,(m x (by simp)).resolve_left n,fun z i ↦ m z (Finset.mem_insert_of_mem i)⟩

theorem cofinalNeighbours (u : S.D x) (r : Red d) (n : ¬ S.CofinalRole x d)
    (F : Finset X) :
    ∃ h, S.Role h d ∧ M.L x h = 3-d ∧
      (∀ z ∈ F, Red (M.L z h) ∨ M.L z h = b) ∧
      ∀ z ∈ F, M.L x z = 3-d → M.L z h = b := by
  classical
  unfold CofinalRole at n
  push Not at n
  obtain ⟨E,bad⟩ := n
  obtain ⟨t,l,p,e,_⟩ := lowReturn u r ∅
  obtain ⟨h,q,f,m⟩ := l.above p (insert x (F ∪ E))
  rw [rd r] at q
  have a := (m x (by simp)).resolve_right fun g ↦ by
    obtain ⟨z,i,a,k⟩ := bad h q g
    exact k ((m z (by simp [i])).resolve_left a)
  have g := (cyc r e a (reverseRed M (show Red (M.L h t) from f.symm ▸ rr r))).1
  exact ⟨h,q,g,fun z i ↦ m z (by simp [i]),fun z i k ↦
    (m z (by simp [i])).resolve_left (comparable M (rr r) k g)⟩

theorem independentNotCofinal (S : Split M b) (r : Red d) :
    Independent M (fun x ↦ S.D x ∧ ¬ S.CofinalRole x d) := by
  classical
  have step {x y} (u : S.D x) (n : ¬ S.CofinalRole x d) (e : M.L x y = 3-d) :
      S.CofinalRole y d := by
    intro F
    obtain ⟨h,p,_,m,a⟩ := cofinalNeighbours u r n (insert y F)
    exact ⟨h,p,a y (by simp) e,fun z i ↦ m z (Finset.mem_insert_of_mem i)⟩
  rintro x y ⟨u,n⟩ ⟨v,k⟩ e
  by_cases f : M.L x y = 3-d
  · exact k (step u n f)
  exact n (step v k ((rev e rfl).trans (by unfold Red at *; omega)))

/-- If role d is cofinal, a contact of that sign at a point of role d lies
below the entire corresponding signed neighbourhood in D. -/
theorem contactBelow (u : S.D x) (a : S.CofinalRole x d)
    (p : S.Role t d) (e : M.L x t = d) (v : S.D y) (f : M.L x y = d) :
    M.L t y = b := by
  classical
  obtain ⟨h,q,g,m⟩ := a {t}
  have th := (m t (by simp)).resolve_left (p.same q)
  have r := p.red
  obtain ⟨s,⟨_,c,j,sc⟩,k,xs,m,_,_⟩ := lowReturn u (rr r) {h}
  rw [rd r] at k
  have sh := (flip M (br S.k) ((m h (by simp)).resolve_left (q.same k))).trans (bd S.k)
  obtain ⟨w,l,_,cl,hw,bw,sw,n⟩ :=
    bridgeReturn u q g (fun _ z i ↦ tri S.k i sc (S.cross j z)) sh
  have eq := ((cyc (rr r) xs (n x u g) sw).1).trans (rd r)
  have tw := step M S.k th hw (comparable M r e eq)
  have wy := step M S.k bw (S.cross cl v) (fun i ↦ comparable M r f eq (reverseRed M i))
  exact step M S.k tw wy (comparable M r e f)

end RACatalog.S0N2.RA79.Deletion.Split
