/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnCuts

/-! # Two linear orders for points with two returning tails -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {x y z : X}

/-- On A, the two strict total orders agree precisely on blue pairs.
Each signed red neighbourhood precedes its centre in a single order. -/
structure OrderPair (M : code.Rep X) (A : X → Prop) (b : ℕ)
    (lt : Bool → X → X → Prop) : Prop where
  irrefl : ∀ i x, A x → ¬ lt i x x
  trans : ∀ i x y z, A x → A y → A z → lt i x y → lt i y z → lt i x z
  total : ∀ i x y, A x → A y → x ≠ y → lt i x y ∨ lt i y x
  agree : ∀ x y, A x → A y → (M.L x y = b ↔ ∀ i, lt i x y)
  sign : ∀ x d, A x → Red d → ∃ i, (∀ y, A y → M.L x y = d → lt i y x) ∧
    Block M (fun y ↦ A y ∧ (x = y ∨ lt i x y))

theorem bothOrders (k : Blue b) (ind : Independent M W) (apart : ∀ q, L q → ¬ W q)
    (cov : ∀ x, L x ∨ H x ∨ W x) (cut : ∀ x y, H x → L y → M.L x y ≠ b)
    (wy : W y) (hz : H z) (nz : y ≠ z) :
    ∃ lt, OrderPair M (Both M L W b) b lt := by
  classical
  obtain ⟨c,chain⟩ := (traceWidth k ind apart cov cut wy hz nz).chains
  let lt (i : Bool) (x y : X) :=
    M.L x y = b ∨ ∃ S : Traces M L W b, c S = i ∧ x ∈ S.val ∧ y ∉ S.val
  have mono (i x y) (a : Both M L W b x) (e : lt i x y)
      (S : Traces M L W b) (m : c S = i) (v : y ∈ S.val) : x ∈ S.val := by
    rcases e with h|⟨T,n,r,s⟩
    · exact Trace.lower k S.property a h v
    rcases chain T S (n.trans m.symm) with sub|sub
    · exact (show T.val ⊆ S.val from sub) r
    exact (s ((show S.val ⊆ T.val from sub) v)).elim
  have irr (i x) (_ : Both M L W b x) : ¬ lt i x x := by
    rintro (h|⟨_,_,m,n⟩)
    · rw [M.L_self] at h
      unfold Blue at k
      omega
    exact n m
  have tr (i x y z) (a : Both M L W b x) (u : Both M L W b y) (v : Both M L W b z)
      (xy : lt i x y) (yz : lt i y z) : lt i x z := by
    rcases xy with h|⟨S,e,m,n⟩
    · rcases yz with g|⟨S,e,m,n⟩
      · exact .inl (bothTrans k ind apart a u v h g)
      exact .inr ⟨S,e,Trace.lower k S.property a h m,n⟩
    exact .inr ⟨S,e,m,fun g ↦ n (mono i y z u yz S e g)⟩
  have sign (x d) (a : Both M L W b x) (r : Red d) :
      ∃ i, (∀ y, Both M L W b y → M.L x y = d → lt i y x) ∧
        Block M (fun y ↦ Both M L W b y ∧ (x = y ∨ lt i x y)) := by
    obtain ⟨S,n,t⟩ := signTrace k ind apart r a
    refine ⟨c S,fun y u h ↦ .inr ⟨S,rfl,t y u h,n⟩,?_⟩
    have sub (y) (h : Both M L W b y ∧ (x = y ∨ lt (c S) x y)) :
        Both M L W b y ∧ y ∉ S.val := by
      refine ⟨h.1,fun m ↦ n ?_⟩
      rcases h.2 with rfl|e
      · exact m
      exact mono _ x y a e S rfl m
    intro y hy
    obtain ⟨e,r,miss⟩ := Trace.block k S.property y (sub y hy)
    exact ⟨e,r,fun z hz ↦ miss z (sub z hz)⟩
  have alt (x y) (ne : x ≠ y) : M.L x y = b ∨ M.L y x = b ∨ Red (M.L x y) := by
    have lim : M.L x y < 5 := M.lt _ _
    have pos := mt (M.eq_zero_iff _ _).mp ne
    by_cases e : M.L x y = 7 - b
    · exact .inr (.inl ((flip M (br k) e).trans (bd k)))
    unfold Red Blue at *
    omega
  refine ⟨lt,irr,tr,fun i x y a u ne ↦ ?_,fun x y a u ↦ ⟨fun h _ ↦ .inl h,fun h ↦ ?_⟩,sign⟩
  · rcases alt x y ne with h|h|r
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    obtain ⟨j,t,_⟩ := sign _ _ a r
    obtain ⟨l,s,_⟩ := sign _ _ u (reverseRed M r)
    have yx := t _ u rfl
    have xy := s _ a rfl
    have diff : j ≠ l := by
      rintro rfl
      exact irr _ _ a (tr _ _ _ _ a u a xy yx)
    have : i = j ∨ i = l := by cases i <;> cases j <;> cases l <;> simp at diff ⊢
    rcases this with rfl|rfl
    · exact .inr yx
    exact .inl xy
  have ne : x ≠ y := by rintro rfl; exact irr _ _ a (h true)
  rcases alt x y ne with e|e|r
  · exact e
  · exact (irr _ _ a (tr _ _ _ _ a u a (h true) (.inl e))).elim
  obtain ⟨i,t,_⟩ := sign _ _ a r
  exact (irr _ _ a (tr _ _ _ _ a u a (h i) (t _ u rfl))).elim

end RACatalog.S0N2.RA79.IndependentCut
