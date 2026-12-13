/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Walls
public import Solution.Theory.RA79.Deletion
public import Solution.Theory.RA79.Cones

/-!
# Independent separators must reach both extremes

Let the blue direction be <. When x in L lies below y in W, both
red signs at x can be witnessed either below y in L or in W.
If W misses a high region, each comparison from L to W persists
along the rest of W. A return through W then places x and both
witnesses in one red neighbourhood, contradicting the block property.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion

namespace IndependentCut
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)

include k cov cut ind

/-- A crossing red edge cannot have a blue midpoint in W in the
forward direction, since all reverse midpoints are already in W. -/
theorem noMiddle (a : L x) (c : W y) (h : H z) (e : M.L x y = b)
    (g : M.L y z = b) (r : Red (M.L x z)) : False := by
  obtain ⟨p,zp,px⟩ := middle M k (reverseRed M r)
  have w := ((cov p).resolve_left fun l ↦ cut _ _ h l zp).resolve_left fun t ↦ cut _ _ t a px
  exact ind y p c w (diagonal M k g zp px e)

/-- Both signs occur within the blue past of y together with W. -/
theorem atExit (a : L x) (c : W y) (e : M.L x y = b) (r : Red d) :
    ∃ u, M.L x u = d ∧ ((L u ∧ M.L u y = b) ∨ W u) := by
  have ne : x ≠ y := fun g ↦ by rw [g,M.L_self] at e; unfold Blue at k; omega
  obtain ⟨u,xu,yu⟩ := bracket M r (br k) ne
  have uy := (flip M (br k) yu).trans (bd k)
  obtain ⟨v,xv,yv⟩ := mixed M k e r
  rcases cov u with l|h|w
  · exact ⟨u,xu,.inl ⟨l,uy⟩⟩
  · rcases cov v with l|t|w
    · exact (cut u v h l (step M k uy yv (comparable M r xu xv))).elim
    · exact (noMiddle k cov cut ind a c t e yv (xv.symm ▸ r)).elim
    exact ⟨v,xv,.inr w⟩
  exact ⟨u,xu,.inr w⟩

/-- For any exit, at least one lower point with a contact in W
has no route back through a later member of W. -/
theorem obstruction (lx : L x) (c : W y) (hx : y ≠ x) :
    ∃ l t, L l ∧ W t ∧ Red (M.L l t) ∧
      ¬ ∃ p, W p ∧ M.L t p = b ∧ M.L p l = b := by
  classical
  by_contra! back
  have persists {u v q} (a : L u) (g : W v) (w : W q)
      (uv : M.L u v = b) (vq : M.L v q = b) : M.L u q = b := by
    apply step M k uv vq
    intro r
    obtain ⟨p,t,qp,pu⟩ := back u q a w r
    exact ind v p g t (diagonal M k vq qp pu uv)
  obtain ⟨s,_,a,⟨t,w,e⟩,both⟩ := manyExits M k cov cut ind lx c hx ∅
  obtain ⟨u,su,i⟩ := atExit k cov cut ind a w e (.inl rfl)
  obtain ⟨v,sv,j⟩ := atExit k cov cut ind a w e (.inr rfl)
  obtain ⟨o,ol,so⟩ := both 1 (.inl rfl)
  obtain ⟨m,ml,sm⟩ := both 2 (.inr rfl)
  let D := ({s,u,v,m,o} : Finset X)
  obtain ⟨l,tl,low⟩ := extreme M (.inl rfl) (br k) t D
  have ll : L l := by
    rcases cov l with l'|h|l'
    · exact l'
    · have hit (q) (lq : L q) (g : q ∈ D) : Red (M.L q l) :=
        (low q g).resolve_right fun a ↦ cut l q h lq ((flip M (br k) a).trans (bd k))
      obtain ⟨d,r,n⟩ := neighbourhood M l s (hit s a (by simp [D]))
      rcases r with rfl|rfl
      · exact (n o (hit o ol (by simp [D])) so).elim
      exact (n m (hit m ml (by simp [D])) sm).elim
    exact (ind _ _ w l' (.inl tl)).elim
  obtain ⟨p,bp,tp,pl⟩ := back l t ll w (reverseRed M (.inl tl))
  have sp := persists a w bp e tp
  have hit (q) (m : q ∈ D) (qp : M.L q p = b) :
      Red (M.L q l) := by
    by_contra n
    have := (low q m).resolve_left n
    have := step M k qp pl n
    unfold Blue at k
    omega
  have extra {q} (r : Red (M.L s q)) (h : (L q ∧ M.L q t = b) ∨ W q) :
      M.L q p = b := by
    rcases h with ⟨g,qt⟩|g
    · exact persists g w bp qt tp
    have ne : q ≠ t := fun eq ↦ rb r k (by rw [eq,e])
    have nz' := mt (M.eq_zero_iff _ _).mp ne
    have nr := ind q t g w
    have lim : M.L q t < 5 := M.lt q t
    by_cases qt : M.L q t = b
    · exact step M k qt tp (ind q p g bp)
    have tq := (flip M (br k) (show M.L q t = 7 - b by
      unfold Blue Red at *; omega)).trans (bd k)
    exact (rb r k (persists a w g e tq)).elim
  obtain ⟨d,r,n⟩ := neighbourhood M l s (hit s (by simp [D]) sp)
  rcases r with rfl|rfl
  · exact n u (hit u (by simp [D]) (extra (.inl su) i)) su
  exact n v (hit v (by simp [D]) (extra (.inr sv) j)) sv

/-- A lower contact with no return through W forces a final segment
of the same sign to stay in W. All return midpoints there lie in L. -/
theorem signedTailOfNoReturn (c : W y) (hz : H z) (nz : y ≠ z)
    {l t : X} (a : L l) (g : W t) (r : Red (M.L l t))
    (no : ¬ ∃ p, W p ∧ M.L t p = b ∧ M.L p l = b) :
    ∃ z, W z ∧ M.L l z = M.L l t ∧
      ∀ h, M.L l h = M.L l t → M.L z h = b →
        W h ∧ ∀ p, M.L h p = b → M.L p l = b → L p := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have revCut (s t) (a : L s) (g : H t) (e : M.L s t = 7 - b) :=
    cut t s g a ((flip M (br k) e).trans (bd k))
  obtain ⟨v,_,i,_,m⟩ := manyExits M (br k) swap revCut ind hz c nz ∅
  obtain ⟨u,j,vu⟩ := m 1 (.inl rfl)
  obtain ⟨q,o,vq⟩ := m 2 (.inr rfl)
  obtain ⟨p,lp,top⟩ := extreme M r k l {t,v,u,q}
  have tp := (top t (by simp)).resolve_left (comparable M r rfl lp)
  -- A later point of this sign cannot be in H.
  have avoidH (h) (lh : M.L l h = M.L l t) (th : M.L t h = b) : ¬ H h := by
    intro hh
    obtain ⟨s,hs,sl⟩ := middle M k (reverseRed M (lh.symm ▸ r))
    have w := ((cov s).resolve_left fun m ↦ cut h s hh m hs).resolve_left fun m ↦ cut s l m a sl
    exact no ⟨s,w,step M k th hs (ind _ _ g w),sl⟩
  have get (s : X) : ∃ w, M.L l w = M.L l t ∧ (l ≠ s → M.L s w = b) := by
    by_cases e : l = s
    · exact ⟨t,rfl,fun n ↦ (n e).elim⟩
    obtain ⟨w,lw,sw⟩ := bracket M r k e
    exact ⟨w,lw,fun _ ↦ sw⟩
  obtain ⟨V,dV,eV⟩ := get v
  obtain ⟨U,dU,eU⟩ := get u
  obtain ⟨Q,dQ,eQ⟩ := get q
  obtain ⟨w,lw,hi⟩ := extreme M r k l {p,V,U,Q}
  have pw := (hi p (by simp)).resolve_left (comparable M r lp lw)
  have tw := step M k tp pw (comparable M r rfl lw)
  have tail (h) (lh : M.L l h = M.L l t) (wh : M.L w h = b) : W h := by
    have th := step M k tw wh (comparable M r rfl lh)
    apply ((cov h).resolve_left ?_).resolve_left (avoidH h lh th)
    intro low
    have hit {s m} (hs : H s) (e : l ≠ s → M.L s m = b) (lm : M.L l m = M.L l t)
        (mm : m ∈ ({p,V,U,Q} : Finset X)) : Red (M.L s h) := by
      by_cases eq : l = s
      · subst s; exact lh.symm ▸ r
      have mw := (hi m mm).resolve_left (comparable M r lm lw)
      have mh := step M k mw wh (comparable M r lm lh)
      exact by_contra fun n ↦ cut s h hs low (step M k (e eq) mh n)
    obtain ⟨d,s,n⟩ := neighbourhood M h v (hit i eV dV (by simp))
    rcases s with rfl|rfl
    · exact n u (hit j eU dU (by simp)) vu
    exact n q (hit o eQ dQ (by simp)) vq
  obtain ⟨z,lz,wz⟩ := get w
  have wz := wz (by intro e; rw [← e,M.L_self] at lw; unfold Red at r; omega)
  refine ⟨z,tail z lz wz,lz,fun h lh zh ↦ ?_⟩
  have wh := step M k wz zh (comparable M r lw (lh))
  have th := step M k tw wh (comparable M r rfl (lh))
  refine ⟨tail h (lh) wh,fun s hs sl ↦ ?_⟩
  rcases cov s with m|m|m
  · exact m
  · exact (cut s l m a sl).elim
  exact (no ⟨s,m,step M k th hs (ind _ _ g m),sl⟩).elim

/-- The separator contains a whole tail of some signed neighbourhood
centred on the lower side. -/
theorem signedTail (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z) :
    ∃ l t, L l ∧ W t ∧ Red (M.L l t) ∧
      ∀ h, M.L l h = M.L l t → M.L t h = b →
        W h ∧ ∀ p, M.L h p = b → M.L p l = b → L p := by
  obtain ⟨l,t,a,g,r,no⟩ := obstruction k cov cut ind lx c hx
  obtain ⟨v,w,lv,tail⟩ := signedTailOfNoReturn k cov cut ind c hz nz a g r no
  exact ⟨l,v,a,w,lv.symm ▸ r,fun h lh ↦ tail h (lh.trans lv)⟩

/-- Arbitrarily high members of W return to a fixed lower point
through L. Their red neighbourhoods and those of their midpoints
cover every prescribed finite sample from H. -/
theorem reaches (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z) :
    ∃ l, L l ∧ ∀ F : Finset X, ∃ h p, W h ∧ L p ∧ Extreme M F b h ∧
      Red (M.L l h) ∧ M.L h p = b ∧ M.L p l = b ∧
      ∀ u ∈ F, H u → Red (M.L u h) ∨ Red (M.L u p) := by
  classical
  obtain ⟨l,t,a,_,r,tail⟩ := signedTail k cov cut ind lx c hx hz nz
  refine ⟨l,a,fun F ↦ ?_⟩
  obtain ⟨h,lh,top⟩ := extreme M r k l (insert t F)
  obtain ⟨w,mid⟩ := tail _ lh ((top t (by simp)).resolve_left (comparable M r rfl lh))
  obtain ⟨p,hp,pl⟩ := middle M k (reverseRed M (lh.symm ▸ r))
  have lp := mid p hp pl
  have hi : Extreme M F b h := fun u m ↦ top u (Finset.mem_insert_of_mem m)
  refine ⟨h,p,w,lp,hi,lh.symm ▸ r,hp,pl,fun u m t ↦ ?_⟩
  exact (hi u m).imp_right fun uh ↦ by_contra fun n ↦ cut u p t lp (step M k uh hp n)

/-- Two fixed blocks cover the upper side. The argument reverses
by interchanging the two sides and the blue directions. -/
theorem twoBlocks (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z) :
    ∃ A B : X → Prop, Block M A ∧ Block M B ∧ ∀ u, H u → A u ∨ B u := by
  classical
  obtain ⟨_,_,more⟩ := reaches k cov cut ind lx c hx hz nz
  choose h p m using more
  let U := Ultrafilter.of (Filter.atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let P (r : Finset X → X) (u : X) := ∀ᶠ F in f, Red (M.L u (r F))
  have block (r) : Block M (P r) := limitBlock M (f := f) r fun _ a ↦ a
  refine ⟨_,_,block h,block p,fun u a ↦ ?_⟩
  by_cases e : P h u
  · exact .inl e
  have nr : ∀ᶠ F in f, ¬ Red (M.L u (h F)) :=
    Ultrafilter.frequently_iff_eventually.mp (Filter.not_eventually.mp e)
  have big : ∀ᶠ F in f, {u} ⊆ F :=
    (Filter.eventually_ge_atTop ({u} : Finset X)).filter_mono (Ultrafilter.of_le _)
  exact .inr ((big.and nr).mono fun F t ↦
    ((m F).2.2.2.2.2.2 u (t.1 (Finset.mem_singleton_self _)) a).resolve_left t.2)

end IndependentCut
end RACatalog.S0N2.RA79
