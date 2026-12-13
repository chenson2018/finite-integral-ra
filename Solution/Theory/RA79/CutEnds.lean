/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutStars
public import Solution.Theory.RA79.NoExit

/-!
# Comparing order and finite tests on an independent separator

For each finite test, every sufficiently late separator point
passes the test. If the test failed cofinally then some upper
point with no exit to W would have cofinally many predecessors
in W. A return from the tail of a lower point rules this out.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {a x y z : X}

def FinalRed (M : code.Rep X) (W : X → Prop) (b : ℕ) (a : X) :=
  ∃ u, W u ∧ ∀ w, W w → M.L u w = b → Red (M.L a w)

def Fails (M : code.Rep X) (W : X → Prop) (b : ℕ) (F : Finset X) :=
  ∀ u, W u → ∃ w, W w ∧ M.L u w = b ∧ ¬ Extreme M F b w

variable (k : Blue b) (ind : Independent M W)
include k

include ind
variable {F : Finset X}

theorem failureSign (bad : Fails M W b F) (fa : FinalRed M W b a) :
    ∃ d, Red d ∧ ∀ u, W u → ∃ w, W w ∧ M.L u w = b ∧ ¬ Extreme M F b w ∧
      M.L a w = d := by
  obtain ⟨v,wv,above⟩ := fa
  by_contra! no
  obtain ⟨i,wi,p⟩ := no 1 (.inl rfl)
  obtain ⟨j,wj,q⟩ := no 2 (.inr rfl)
  have later (u s) (wu : W u) (ws : W s) : ∃ t, W t ∧ M.L u t = b ∧ M.L s t = b := by
    by_cases us : M.L u s = b
    · obtain ⟨t,w,st,_⟩ := bad s ws
      exact ⟨t,w,step M k us st (ind _ _ wu w),st⟩
    obtain ⟨t,w,ut,_⟩ := bad u wu
    by_cases eq : u = s
    · exact ⟨t,w,ut,eq ▸ ut⟩
    have nr := ind _ _ wu ws
    have lim : M.L u s < 5 := M.lt _ _
    have nz := mt (M.eq_zero_iff _ _).mp eq
    have su := (flip M (br k) (show M.L u s = 7 - b by unfold Blue Red at *; omega)).trans (bd k)
    exact ⟨t,w,ut,step M k su ut (ind _ _ ws w)⟩
  obtain ⟨t,wt,it,jt⟩ := later i j wi wj
  obtain ⟨s,ws,ts,vs⟩ := later t v wt wv
  obtain ⟨w,ww,sw,n⟩ := bad s ws
  have tw := step M k ts sw (ind _ _ wt ww)
  rcases above w ww (step M k vs sw (ind _ _ wv ww)) with e|e
  · exact p w ww (step M k it tw (ind _ _ wi ww)) n e
  exact q w ww (step M k jt tw (ind _ _ wj ww)) n e

theorem noExitTail (bad : Fails M W b F) (fa : FinalRed M W b a) :
    ∃ d t, Red d ∧ M.L a t = d ∧
      (∀ u, W u → ∃ w, W w ∧ M.L u w = b ∧ ¬ Extreme M F b w ∧ M.L a w = d) ∧
      ∀ h, M.L a h = d → M.L t h = b →
        (∀ w, W w → M.L h w ≠ b) ∧
        ∀ u, W u → ∃ w, W w ∧ M.L u w = b ∧ M.L w h = b := by
  obtain ⟨d,r,m⟩ := failureSign k ind bad fa
  obtain ⟨t,at',high⟩ := signedThreshold k a r F
  refine ⟨d,t,r,at',m,fun h ah th ↦ ?_⟩
  have before (u) (wu : W u) : ∃ w, W w ∧ M.L u w = b ∧ M.L w h = b := by
    obtain ⟨w,ww,uw,n,aw⟩ := m u wu
    refine ⟨w,ww,uw,?_⟩
    have nr := comparable M r ah aw
    have ne : h ≠ w := by rintro rfl; exact n (high _ ah th)
    have nz := mt (M.eq_zero_iff _ _).mp ne
    have lim : M.L h w < 5 := M.lt _ _
    have hw : M.L h w ≠ b := fun e ↦ n (high w aw (step M k th e (comparable M r at' aw)))
    exact (flip M (br k) (show M.L h w = 7 - b by unfold Blue Red at *; omega)).trans (bd k)
  refine ⟨fun u wu hu ↦ ?_,before⟩
  obtain ⟨w,_,uw,wh⟩ := before u wu
  exact tri k hu uw wh

variable (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z)
include cov cut disj wy hz

/-- A finite test excludes all lower points from the high region. -/
theorem excludeLower :
    ∃ E : Finset X, ∀ h, Extreme M E b h → ¬ L h := by
  classical
  have swap (i) : H i ∨ L i ∨ W i := by have := cov i; tauto
  have rc (i j) (l : L i) (g : H j) (e : M.L i j = 7 - b) :=
    cut j i g l ((flip M (br k) e).trans (bd k))
  obtain ⟨o,_,ho,_,both⟩ := manyExits M (br k) swap rc ind hz wy
    (fun e ↦ disj z hz (e ▸ wy)) ∅
  obtain ⟨i,hi,oi⟩ := both 1 (.inl rfl)
  obtain ⟨j,hj,oj⟩ := both 2 (.inr rfl)
  refine ⟨{o,i,j},fun h ext l ↦ ?_⟩
  have hit (q) (hq : H q) (e : q ∈ ({o,i,j} : Finset X)) :=
    (ext q e).resolve_right (cut q h hq l)
  obtain ⟨c,red,n⟩ := neighbourhood M h o (hit o ho (by simp))
  rcases red with rfl|rfl
  · exact n i (hit i hi (by simp)) oi
  exact n j (hit j hj (by simp)) oj

/-- A cofinally failing test would give an upper point with no
exit to W and cofinally many separator predecessors. -/
theorem noExitUpper (bad : Fails M W b F) (fa : FinalRed M W b a) :
    ∃ h, H h ∧ (∀ w, W w → M.L h w ≠ b) ∧
      ∀ u, W u → ∃ w, W w ∧ M.L u w = b ∧ M.L w h = b := by
  classical
  obtain ⟨d,t,r,at',_,no⟩ := noExitTail k ind bad fa
  obtain ⟨E,exclude⟩ := excludeLower k ind cov cut disj wy hz
  obtain ⟨h,ah,hi⟩ := extreme M r k a (insert t E)
  obtain ⟨block,under⟩ := no h ah ((hi _ (by simp)).resolve_left (comparable M r at' ah))
  have notL := exclude h (fun i e ↦ hi i (Finset.mem_insert_of_mem e))
  refine ⟨h,((cov h).resolve_left notL).resolve_right ?_,block,under⟩
  intro w
  obtain ⟨w',gw',hw',_⟩ := under h w
  exact block w' gw' hw'

variable (apart : ∀ q, L q → ¬ W q) (lx : L x)
include apart lx

theorem finalMany :
    Set.Infinite {a | H a ∧ FinalRed M W b a} := by
  classical
  obtain ⟨p,⟨lp,_,v,wv,pv⟩,_,_,d,t,u,r,pt,pu,rect⟩ :=
    (rectangles k cov cut ind apart disj lx wy hz ∅).nonempty
  intro fin
  obtain ⟨a,pa,hi⟩ := extreme M r k p (insert t fin.toFinset)
  obtain ⟨ha,_,m,_⟩ := RectangleEnds.upper k r cov cut ind disj lp wv pv pt pu rect pa
    ((hi t (by simp)).resolve_left (comparable M r pt pa))
  have mem := fin.mem_toFinset.mpr ⟨ha,v,wv,m⟩
  have bad := hi a (Finset.mem_insert_of_mem mem)
  rw [M.L_self] at bad
  unfold Red Blue at *
  omega

/-- An upper point with no exit to W is red to an entire final
segment of W. -/
theorem noExitFinal {h : X} (hh : H h) (no : ∀ w, W w → M.L h w ≠ b) :
    FinalRed M W b h := by
  classical
  obtain ⟨p,⟨lp,_,v,wv,pv⟩,_,_,d,t,u,r,pt,pu,rect⟩ :=
    (rectangles k cov cut ind apart disj lx wy hz ∅).nonempty
  obtain ⟨a,pa,hi⟩ := extreme M r k p {t}
  have ta := (hi _ (by simp)).resolve_left (comparable M r pt pa)
  have hit := (RectangleEnds.upper k r cov cut ind disj lp wv pv pt pu rect pa ta).2.2.1
  obtain ⟨s,ps,above⟩ := signedThreshold k p (rr r) {h}
  obtain ⟨c,pc,high⟩ := extreme M (rr r) k p {s,u,v}
  have sc := (high _ (by simp)).resolve_left (comparable M (rr r) ps pc)
  have uc := (high _ (by simp)).resolve_left (comparable M (rr r) pu pc)
  have wc := (rect a c pa ta pc uc).2.1
  have vc := (high _ (by simp)).resolve_left (ind _ _ wv wc)
  have back : ¬ ∃ i, W i ∧ M.L c i = b ∧ M.L i p = b := by
    rintro ⟨i,w,ci,ip⟩
    exact tri k vc ci (step M k ip pv (ind _ _ w wv))
  obtain ⟨o,_,po,tail⟩ := signedTailOfNoReturn k cov cut ind wc hz
    (fun e ↦ disj z hz (e ▸ wc)) lp wc (pc.symm ▸ rr r) back
  refine ⟨c,wc,fun w ww cw ↦ ?_⟩
  have vw := step M k vc cw (ind _ _ wv ww)
  by_contra nr
  have ne : w ≠ h := fun e ↦ disj h hh (e ▸ ww)
  have lim : M.L h w < 5 := M.lt _ _
  have nz := mt (M.eq_zero_iff _ _).mp (Ne.symm ne)
  have hw := no w ww
  have wh := (flip M (br k) (show M.L h w = 7 - b by unfold Blue Red at *; omega)).trans (bd k)
  have miss := noExitObstruction k cov cut ind hh no ww wh
    (show Red (M.L p o) from (po.trans pc).symm ▸ rr r) (fun q e ↦ tail q (e.trans po))
  have pw := (cyc r pa (by_contra fun n ↦ miss (step M k pv vw n)) (hit _ ww vw)).1
  have top := above w pw (step M k sc cw (comparable M (rr r) ps pw))
  exact hw ((top _ (by simp)).resolve_left nr)

/-- The order on the separator reaches the extreme filter of the
whole representation. Reverse blue and swap the sides for the other end. -/
theorem eventuallyExtreme (G : Finset X) :
    ∃ v, W v ∧ ∀ w, W w → M.L v w = b → Extreme M G b w := by
  classical
  by_contra! bad
  obtain ⟨a,_,fa⟩ := (finalMany k ind cov cut disj wy hz apart lx).nonempty
  obtain ⟨h,hh,no,below⟩ := noExitUpper k ind cov cut disj wy hz (F := G) bad fa
  obtain ⟨v,wv,rule⟩ := noExitFinal k ind cov cut disj wy hz apart lx hh no
  obtain ⟨w,ww,vw,wh⟩ := below v wv
  exact rb (reverseRed M (rule _ ww vw)) k wh

end RACatalog.S0N2.RA79.IndependentCut
