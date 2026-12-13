/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CoreRed

/-!
# A bound on the sides of an independent separator

Use a previous point of the chain as an anchor. Once beyond two
cutoffs in W, a red contact of that anchor is high over the prescribed
test. This local fact suffices because a possible return through W
would have to be red to the anchor.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {a x y z : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q)

include k in
theorem lateRed (G : Finset X) (ba : Both M L W b a) (rd : Red d) :
    ∃ t, W t ∧ M.L a t = d ∧
      ∀ h, M.L a h = d → M.L t h = b → W h ∧ Extreme M G b h := by
  classical
  obtain ⟨s,_,as',tail⟩ := ba d rd
  obtain ⟨t,wt,at',rule⟩ := lateThreshold k G rd as' tail
  exact ⟨t,wt,at',fun h ah th ↦ ⟨(rule h ah th).1,(rule h ah th).2.1⟩⟩

include k cov cut ind apart

/-- Even a nonempty subset closed downwards within Between
must contain a point missing a returning sign. -/
theorem noLowerIteration (disj : ∀ q, H q → ¬ W q) (hz : H z) (G : Finset X)
    {A : X → Prop} (aa : A a) (inside : ∀ x, A x → Between M L W b G x)
    (lower : ∀ x y, Between M L W b G x → A y → M.L x y = b → A x)
    (all : ∀ x, A x → Both M L W b x) : False := by
  classical
  have closed (p) (h : A p) : Both M L W b p ∧
      ∀ d, Red d → ∃ t, W t ∧ M.L p t = d ∧
        ∀ w, M.L p w = d → M.L t w = b → W w ∧
          ∀ q, M.L w q = b → M.L q p = b → A q := by
    refine ⟨all p h,fun d r ↦ ?_⟩
    obtain ⟨t,u,v,f⟩ := (closedOfBoth k G p (all p h)).2 d r
    exact ⟨t,u,v,fun w i j ↦ ⟨(f w i j).1,fun q m n ↦ lower q p ((f w i j).2 q m n) h n⟩⟩
  have chain : Independent M A :=
    fun _ _ s t ↦ noRedBoth k ind apart s (closed _ t).1 closed (fun _ e ↦ (inside _ e).1)
  have ba := (closed _ aa).1
  obtain ⟨i,wi,ai,ri⟩ := lateRed k G ba (.inl rfl)
  obtain ⟨j,wj,aj,rj⟩ := lateRed k G ba (.inr rfl)
  obtain ⟨o,wo,ao⟩ := (inside _ aa).2.2
  obtain ⟨s,_,as',tail⟩ := (closed _ aa).2 1 (.inl rfl)
  obtain ⟨u,au,hi⟩ := extreme M (.inl rfl) k a {s,i,j,o}
  have su := (hi s (by simp)).resolve_left (comparable M (.inl rfl) as' au)
  obtain ⟨wu,mid⟩ := tail u au su
  obtain ⟨p,up,pa⟩ := middle M k (reverseRed M (.inl au))
  have ap := mid _ up pa
  obtain ⟨y,wy,py⟩ := (inside _ ap).2.2
  have uy := step M k up py (ind _ _ wu wy)
  have bp := (closed _ ap).1
  obtain ⟨E,sub,rule⟩ := avoid k ind apart (insert p G)
  have old (t) (h : Between M L W b E t) : Between M L W b G t := by
    obtain ⟨v,m,f,n⟩ := h.2.1
    exact ⟨h.1,⟨v,m,fun _ i ↦ f _ (sub (Finset.mem_insert_of_mem i)),n⟩,h.2.2⟩
  have safe (t) (h : Between M L W b E t) : ¬ Red (M.L p t) := by
    obtain ⟨v,m,f,n⟩ := h.2.1
    exact rule v m f t h.1 n p (by simp) bp
  apply coreRed k cov cut ind (inside _ ap).1 bp apart safe
    (fun t h tp ↦ all t (lower t p (old t h) ap tp)) wy py ⟨z,hz,fun e ↦ disj z hz (e ▸ wy)⟩
  rintro x lx rx _ ⟨t,at',xt,tp⟩ ⟨v,wv,yv,vx⟩
  have uv := step M k uy yv (ind _ _ wu wv)
  have before (q) (wq : W q) (m : q ∈ ({s,i,j,o} : Finset X)) :=
    step M k ((hi _ m).resolve_left (ind _ _ wq wu)) uv (ind _ _ wq wv)
  have iv := before i wi (by simp)
  have jv := before j wj (by simp)
  have nr : ¬ Red (M.L a x) := by
    intro r
    apply apart _ lx
    rcases r with e|e
    · exact (ri x e (step M k iv vx (comparable M (.inl rfl) ai e))).1
    exact (rj x e (step M k jv vx (comparable M (.inr rfl) aj e))).1
  have xa := step M k xt (step M k tp pa (chain _ _ (lower t p (old t at') ap tp) aa))
    fun r ↦ nr (reverseRed M r)
  have av := diagonal M k ao (before o wo (by simp)) vx xa
  have high : Extreme M G b v := by
    rcases av with e|e
    · exact (ri v e iv).2
    exact (rj v e jv).2
  exact chain p x ap (lower x a ⟨lx,⟨v,wv,high,vx⟩,contactExit k bp rx⟩ aa xa) rx

theorem noIteration (disj : ∀ q, H q → ¬ W q) (hz : H z) (G : Finset X)
    (aa : Between M L W b G a)
    (closed : ∀ p, Between M L W b G p → Both M L W b p ∧
      ∀ d, Red d → ∃ t, W t ∧ M.L p t = d ∧
        ∀ h, M.L p h = d → M.L t h = b → W h ∧
          ∀ q, M.L h q = b → M.L q p = b → Between M L W b G q) : False := by
  exact noLowerIteration k cov cut ind apart disj hz G aa
    (fun _ h ↦ h) (fun _ _ h _ _ ↦ h) (fun p h ↦ (closed p h).1)

theorem threeColours (disj : ∀ q, H q → ¬ W q) (lx : L x) (wy : W y) (hz : H z) :
    ColoursOn M H 3 := by
  by_contra four
  obtain ⟨G,inf,closed⟩ := iteration k cov cut ind lx wy
    (fun e ↦ apart x lx (e ▸ wy)) hz (fun e ↦ disj z hz (e ▸ wy)) four
  obtain ⟨a,aa⟩ := inf.nonempty
  exact noIteration k cov cut ind apart disj hz G aa closed

end RACatalog.S0N2.RA79.IndependentCut
