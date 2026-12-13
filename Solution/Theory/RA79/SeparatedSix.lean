/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TailCuts

/-!
# Both signed tails at a single point of an independent cut in 79₈₃

When the upper side requires four colours, fix an upper red edge below
arbitrarily high separator points on a single signed tail. From one such
point return through a lower point p. Then p has a blue exit to the same
tail. At a later occurrence of the edge, every red neighbour of p above
the separator point lies in the separator, for either red direction.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {x y z : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)

include k cov cut ind

/-- One can put a lower point between two separator points above
the same upper red edge. The first point may be taken arbitrarily high. -/
theorem sharedEdge (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z)
    (four : ¬ ColoursOn M H 3) (F : Finset X) :
    ∃ i j h p v w, H i ∧ H j ∧ Red (M.L i j) ∧ W h ∧ L p ∧ W v ∧ W w ∧
      Extreme M F b h ∧ M.L i h = b ∧ M.L j h = b ∧ M.L h p = b ∧
      M.L p v = b ∧ M.L v w = b ∧ M.L i w = b ∧ M.L j w = b := by
  classical
  obtain ⟨l,t,_,_,r,tail⟩ := signedTail k cov cut ind lx c hx hz nz
  obtain ⟨E,test⟩ := edgeBelow b four
  choose w lab top using fun G : Finset X ↦ extreme M r k l (insert t (E ∪ F ∪ G))
  have th (G) := (top G t (by simp)).resolve_left (comparable M r rfl (lab G))
  have mem (G) := tail (w G) (lab G) (th G)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have pairs : ∀ᶠ G in f, ∃ i j : ↥E, H i ∧ H j ∧ Red (M.L i j) ∧
      M.L i (w G) = b ∧ M.L j (w G) = b := by
    apply Eventually.of_forall
    intro G
    obtain ⟨u,g,v,h,s⟩ := test (w G) fun a e ↦ top G a (by simp [e])
    exact ⟨⟨u,g⟩,⟨v,h⟩,s⟩
  obtain ⟨i,rest⟩ := Ultrafilter.eventually_exists_iff.mp pairs
  obtain ⟨j,good⟩ := Ultrafilter.eventually_exists_iff.mp rest
  obtain ⟨G,a,d,e,ih,jh⟩ := good.exists
  obtain ⟨p,hp,pl⟩ := middle M k (reverseRed M ((lab G).symm ▸ r))
  have ne : l ≠ p := by intro eq; rw [eq,M.L_self] at pl; unfold Blue at k; omega
  obtain ⟨v,lv,pv⟩ := bracket M r k ne
  have hv := step M k hp pv (comparable M r (lab G) lv)
  have wv := (tail v lv (step M k (th G) hv (comparable M r rfl lv))).1
  have big : ∀ᶠ D in f, {v} ⊆ D :=
    (eventually_ge_atTop ({v} : Finset X)).filter_mono (Ultrafilter.of_le _)
  obtain ⟨D,sub,_,_,_,iw,jw⟩ := (big.and good).exists
  have vd := sub (Finset.mem_singleton_self v)
  exact ⟨i,j,w G,p,v,w D,a,d,e,(mem G).1,(mem G).2 p hp pl,wv,(mem D).1,
    fun u m ↦ top G u (by simp [m]),ih,jh,hp,pv,
    (top D v (by simp [vd])).resolve_left (ind _ _ wv (mem D).1),iw,jw⟩

/-- Both signed neighbourhoods end in W with all reverse midpoints in L. -/
def Both (M : code.Rep X) (L W : X → Prop) (b : ℕ) (p : X) :=
  ∀ d, Red d → ∃ t, W t ∧ M.L p t = d ∧
    ∀ u, M.L p u = d → M.L t u = b →
      W u ∧ ∀ s, M.L u s = b → M.L s p = b → L s

theorem ofShared {i j h p v w : X} (c : W y) (hz : H z) (nz : y ≠ z)
    (a : H i) (g : H j) (r : Red (M.L i j)) (lp : L p) (wv : W v) (ww : W w)
    (ih : M.L i h = b) (jh : M.L j h = b) (hp : M.L h p = b) (pv : M.L p v = b)
    (vw : M.L v w = b) (iw : M.L i w = b) (jw : M.L j w = b) : Both M L W b p := by
  intro d rd
  have ne : p ≠ w := by
    intro eq
    exact ind v v wv wv (diagonal M k vw (eq ▸ pv) vw (eq ▸ pv))
  obtain ⟨q,pq,wq⟩ := bracket M rd k ne
  have red : Red (M.L p q) := pq.symm ▸ rd
  have no {s} (ws : W s) (qs : M.L q s = b) (sp : M.L s p = b) : False :=
    tri k vw (step M k wq qs (ind _ _ ww ws)) (step M k sp pv (ind _ _ ws wv))
  have wq' : W q := by
    rcases cov q with l|u|m
    · exact (aboveEdge k cut a g r p q ⟨lp,h,ih,jh,hp⟩ ⟨l,w,iw,jw,wq⟩ red).elim
    · obtain ⟨s,qs,sp⟩ := middle M k (reverseRed M red)
      have ws := ((cov s).resolve_left fun l ↦ cut _ _ u l qs).resolve_left fun t ↦ cut _ _ t lp sp
      exact (no ws qs sp).elim
    exact m
  obtain ⟨t,wt,pt,tail⟩ := signedTailOfNoReturn k cov cut ind c hz nz lp wq' red
    (fun ⟨_,s,e,m⟩ ↦ no s e m)
  exact ⟨t,wt,pt.trans pq,fun u pu ↦ tail u (pu.trans pq.symm)⟩

/-- At the same lower point, both signed neighbourhoods eventually
lie in the separator. Every blue return from either tail lies in L. -/
theorem bothTails (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z)
    (four : ¬ ColoursOn M H 3) (F : Finset X) :
    ∃ h p v, W h ∧ L p ∧ W v ∧ Extreme M F b h ∧ M.L h p = b ∧ M.L p v = b ∧
      ∀ d, Red d → ∃ t, W t ∧ M.L p t = d ∧
        ∀ u, M.L p u = d → M.L t u = b →
          W u ∧ ∀ s, M.L u s = b → M.L s p = b → L s := by
  obtain ⟨i,j,h,p,v,w,a,g,r,wh,lp,wv,ww,hi,ih,jh,hp,pv,vw,iw,jw⟩ :=
    sharedEdge k cov cut ind lx c hx hz nz four F
  exact ⟨h,p,v,wh,lp,wv,hi,hp,pv,ofShared k cov cut ind c hz nz
    a g r lp wv ww ih jh hp pv vw iw jw⟩

end RACatalog.S0N2.RA79.IndependentCut
