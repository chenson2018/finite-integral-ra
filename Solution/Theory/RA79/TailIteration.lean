/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SeparatedSix

/-!
# Iterating returns to both signed tails

There is a single finite threshold beyond which every separator point
has a red edge below it recurring arbitrarily high in the separator.
Consequently lower points lying above such a separator point and below
any separator point have both tails. All sufficiently late returns from
either tail have this same property.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {x y z : X}

def Repeat (M : code.Rep X) (W : X → Prop) (b : ℕ) (i j : X) :=
  ∀ F : Finset X, ∃ w, W w ∧ Extreme M F b w ∧ M.L i w = b ∧ M.L j w = b

theorem recurringTest (W : X → Prop) (b : ℕ) (four : ¬ ColoursOn M H 3) :
    ∃ G : Finset X, ∀ h, W h → Extreme M G b h →
      ∃ i j, H i ∧ H j ∧ Red (M.L i j) ∧ M.L i h = b ∧ M.L j h = b ∧ Repeat M W b i j := by
  classical
  obtain ⟨F,test⟩ := edgeBelow b four
  have bad (i j : X) : ∃ E : Finset X,
      ∀ h, W h → Extreme M E b h → M.L i h = b → M.L j h = b → Repeat M W b i j := by
    by_cases r : Repeat M W b i j
    · exact ⟨∅,fun _ _ _ _ _ ↦ r⟩
    unfold Repeat at r
    push Not at r
    obtain ⟨E,m⟩ := r
    exact ⟨E,fun h w t a c ↦ (m h w t a c).elim⟩
  choose E m using bad
  let G := F ∪ F.biUnion fun i ↦ F.biUnion (E i)
  refine ⟨G,fun h wh hi ↦ ?_⟩
  obtain ⟨i,u,j,v,a,c,r,e,g⟩ := test h fun p f ↦ hi p (Finset.mem_union_left _ f)
  exact ⟨i,j,a,c,r,e,g,m i j h wh (fun p f ↦ hi p (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,u,Finset.mem_biUnion.mpr ⟨j,v,f⟩⟩))) e g⟩

/-- A lower point between members of W, with the first high over G. -/
def Between (M : code.Rep X) (L W : X → Prop) (b : ℕ) (G : Finset X) (p : X) :=
  L p ∧ (∃ h, W h ∧ Extreme M G b h ∧ M.L h p = b) ∧ ∃ v, W v ∧ M.L p v = b

theorem signedThreshold (k : Blue b) (a : X) {d : ℕ} (r : Red d) (F : Finset X) :
    ∃ t, M.L a t = d ∧ ∀ h, M.L a h = d → M.L t h = b → Extreme M F b h := by
  classical
  have pick (i) : ∃ z, a ≠ i → M.L a z = d ∧ M.L i z = b := by
    by_cases ne : a = i
    · exact ⟨a,fun h ↦ (h ne).elim⟩
    obtain ⟨z,e,g⟩ := bracket M r k ne
    exact ⟨z,fun _ ↦ ⟨e,g⟩⟩
  choose u spec using pick
  obtain ⟨t,at',hi⟩ := extreme M r k a (F.image u)
  refine ⟨t,at',fun h ah th i f ↦ ?_⟩
  by_cases ne : a = i
  · subst i; exact .inl (ah.symm ▸ r)
  obtain ⟨au,iu⟩ := spec i ne
  have ut := (hi _ (Finset.mem_image_of_mem _ f)).resolve_left (comparable M r au at')
  exact or_iff_not_imp_left.mpr (step M k iu (step M k ut th (comparable M r au ah)))

/-- Move a signed cutoff far enough to pass a prescribed test.
Every return also has an exit to W in this signed order. -/
theorem lateThreshold {a s : X} {d : ℕ} (k : Blue b) (G : Finset X) (rd : Red d)
    (as' : M.L a s = d) (tail : ∀ h, M.L a h = d → M.L s h = b →
      W h ∧ ∀ q, M.L h q = b → M.L q a = b → L q) :
    ∃ t, W t ∧ M.L a t = d ∧
      ∀ h, M.L a h = d → M.L t h = b → W h ∧ Extreme M G b h ∧
        ∀ q, M.L h q = b → M.L q a = b → L q ∧ ∃ v, W v ∧ M.L q v = b := by
  classical
  obtain ⟨u,au,above⟩ := signedThreshold k a rd G
  obtain ⟨t,at',hi⟩ := extreme M rd k a {s,u}
  have st := (hi s (by simp)).resolve_left (comparable M rd as' at')
  have ut := (hi u (by simp)).resolve_left (comparable M rd au at')
  refine ⟨t,(tail t at' st).1,at',fun h ah th ↦ ?_⟩
  have sh := step M k st th (comparable M rd as' ah)
  obtain ⟨wh,mid⟩ := tail h ah sh
  refine ⟨wh,above h ah (step M k ut th (comparable M rd au ah)),
    fun q hq qa ↦ ⟨mid q hq qa,?_⟩⟩
  have ne : a ≠ q := by intro e; rw [e,M.L_self] at qa; unfold Blue at k; omega
  obtain ⟨v,av,qv⟩ := bracket M rd k ne
  have hv := step M k hq qv (comparable M rd ah av)
  exact ⟨v,(tail _ av (step M k sh hv (comparable M rd as' av))).1,qv⟩

theorem closedOfBoth (k : Blue b) (G : Finset X) (p : X) (both : Both M L W b p) :
    Both M L W b p ∧ ∀ d, Red d → ∃ t, W t ∧ M.L p t = d ∧
      ∀ h, M.L p h = d → M.L t h = b → W h ∧
        ∀ q, M.L h q = b → M.L q p = b → Between M L W b G q := by
  refine ⟨both,fun d rd ↦ ?_⟩
  obtain ⟨s,_,ps,tail⟩ := both d rd
  obtain ⟨t,wt,pt,rule⟩ := lateThreshold k G rd ps tail
  refine ⟨t,wt,pt,fun h ph th ↦ ?_⟩
  obtain ⟨w,top,mid⟩ := rule h ph th
  exact ⟨w,fun q hq qp ↦ ⟨(mid q hq qp).1,⟨h,w,top,hq⟩,(mid q hq qp).2⟩⟩

variable (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
include k cov cut ind

/-- There are infinitely many lower points with both tails. One
threshold works for every iteration, with the cutoff in each signed
neighbourhood allowed to depend on its centre and sign. -/
theorem iteration (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z)
    (four : ¬ ColoursOn M H 3) :
    ∃ G : Finset X, Set.Infinite {p | Between M L W b G p} ∧
      ∀ p, Between M L W b G p → Both M L W b p ∧
        ∀ d, Red d → ∃ t, W t ∧ M.L p t = d ∧
          ∀ h, M.L p h = d → M.L t h = b → W h ∧
            ∀ q, M.L h q = b → M.L q p = b → Between M L W b G q := by
  classical
  obtain ⟨G,test⟩ := recurringTest W b four
  refine ⟨G,?_,?_⟩
  · intro fin
    obtain ⟨h,p,v,a,l,m,hi,hp,pv,_⟩ :=
      bothTails k cov cut ind lx c hx hz nz four (G ∪ fin.toFinset)
    have b' : Between M L W b G p :=
      ⟨l,⟨h,a,fun t u ↦ hi t (Finset.mem_union_left _ u),hp⟩,v,m,pv⟩
    have t := hi p (Finset.mem_union_right _ (fin.mem_toFinset.mpr b'))
    rw [flip M k hp] at t
    unfold Red Blue at *
    omega
  rintro p ⟨l,⟨u,a,top,up⟩,v,m,pv⟩
  obtain ⟨i,j,r,s,e,f,g,more⟩ := test u a top
  obtain ⟨w,n,hi,iw,jw⟩ := more {v}
  have vw := (hi v (by simp)).resolve_left (ind _ _ m n)
  have both := ofShared k cov cut ind c hz nz r s e l m n f g up pv vw iw jw
  exact closedOfBoth k G p both

end RACatalog.S0N2.RA79.IndependentCut
