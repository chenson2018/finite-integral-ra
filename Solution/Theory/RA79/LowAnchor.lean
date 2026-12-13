/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Centres

/-!
# Low points below a leaf of a limiting wall for 79₈₃

If arbitrarily low leaves of a fixed centre occur in the wall, choose
the opposite extreme in the upper class. When the new wall misses the
old one, the new cut puts that centre below every other old wall point
with which it has a blue comparison.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

private theorem topOfSparse {x : X} (sx : SparseAt M P.W x) {d : ℕ}
    (rd : Red d) (F : Finset X) :
    ∃ h, P.forward.H h ∧ M.L x h = d ∧ ∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3 := by
  obtain ⟨h,hh,xh,high⟩ := (BlueDual.reflect P).forward.lowSign
    ((BlueDual.sparse P x).mpr sx) rd F
  refine ⟨h,(BlueDual.invol _).symm.trans (congrArg BlueDual.swap hh),
    (BlueDual.invol _).symm.trans ((congrArg BlueDual.swap xh).trans (BlueDual.fixed rd)),?_⟩
  intro t e
  exact (high t e).imp (BlueDual.red _).mp
    (fun eq ↦ (BlueDual.invol _).symm.trans (congrArg BlueDual.swap eq))

private theorem sparseNeighbour (star : StarForest M P.W) {p y : X} (wp : P.W p)
    (inf : Set.Infinite {u | P.W u ∧ Red (M.L p u)}) (wy : P.W y)
    (py : Red (M.L p y)) : ∀ u, P.W u → Red (M.L y u) → u = p := by
  apply (star p y wp wy py).resolve_left
  intro only
  exact inf ((Set.finite_singleton y).subset fun u hu ↦ only u hu.1 hu.2)

private theorem lowAtCentre
    (none : ¬ Nested M) (star : StarForest M P.W)
    (disj : ∀ Q : Frame M, Set.Finite {x | P.forward.H x ∧ Q.forward.H x} →
      ∀ x, P.W x → ¬ Q.W x)
    (full : FullInto M P.W P.forward.L)
    {q p y : X} (wq : P.W q) (wp : P.W p) (qp : M.L q p = 3)
    (inf : Set.Infinite {u | P.W u ∧ Red (M.L p u)}) (py : Red (M.L p y))
    (F : Finset X) :
    ∃ l, P.forward.L l ∧ M.L l y = 3 ∧ ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := by
  classical
  have : Nonempty X := ⟨p⟩
  by_contra! no
  obtain ⟨a,la,pa⟩ := full p wp _ py
  have pick (T : Finset X) : ∃ l h w, Return M T l h w ∧ P.forward.H h ∧
      ¬ Red (M.L p h) ∧ ¬ Red (M.L q l) := by
    obtain ⟨l,pl,lo⟩ := extreme M py (.inr rfl) p (insert a (insert y (F ∪ T)))
    have ly := flip M (.inr rfl) ((lo y (by simp)).resolve_left (comparable M py rfl pl))
    have wl : P.W l := by
      rcases P.forward.cover l with ll | hl | wl
      · obtain ⟨t,ft,n,b⟩ := no l ll ly
        exact (b ((lo t (by simp [ft])).resolve_left n)).elim
      · have al := (lo a (by simp)).resolve_left (comparable M py pa pl)
        exact (P.forward.cut _ _ hl la (flip M (.inr rfl) al)).elim
      · exact wl
    have lp := reverseRed M (pl.symm ▸ py : Red (M.L p l))
    have leaf := P.sparseNeighbour star wp inf wl (reverseRed M lp)
    have sl : SparseAt M P.W l :=
      (Set.finite_singleton p).subset fun u hu ↦ leaf u hu.1 hu.2
    obtain ⟨h,hh,lh,hi⟩ := P.topOfSparse sl lp T
    have edge : Red (M.L l h) := lh.symm ▸ lp
    obtain ⟨w,hw,wl'⟩ := middle M (.inl rfl) (reverseRed M edge)
    refine ⟨l,h,w,⟨edge,hw,wl',fun t e ↦ lo t (by simp [e]),hi⟩,
      hh,comparable M lp rfl lh,fun r ↦ ?_⟩
    rw [leaf q wq (reverseRed M r),M.L_self] at qp
    contradiction
  choose l h w ret old ph ql using pick
  obtain ⟨Q,hit⟩ := frameOfReturns M l h w ret
  have hh : Set.Finite {x | P.forward.H x ∧ Q.forward.H x} := by
    apply overlap M none (P.colourRich (.inr rfl))
    intro T
    obtain ⟨D,s,e⟩ := hit T
    refine ⟨_,fun t ↦ ?_,old D,fun x fx a ↦ ((ret D).sides (s fx)).2 ((e _ fx).trans a)⟩
    have := (ret D).high _ (s t)
    rw [M.L_self] at this
    unfold Red at this
    omega
  obtain ⟨D,s,e⟩ := hit {p,q}
  have lp : Q.forward.L p := by
    refine ((Q.forward.cover p).resolve_right fun h' ↦ ph D ?_)
    have m : p ∈ ({p,q} : Finset X) := by simp
    exact ((ret D).sides (s m)).2 ((e p m).trans (h'.resolve_right (disj Q hh p wp)))
  have hq : Q.forward.H q := by
    refine ((Q.forward.cover q).resolve_left fun l' ↦ ql D ?_).resolve_right (disj Q hh q wq)
    have m : q ∈ ({p,q} : Finset X) := by simp
    exact ((ret D).sides (s m)).1 ((e q m).trans l')
  exact Q.forward.cut _ _ hq lp qp

/-- With disjoint walls whenever the upper sides meet finitely, a
single leaf has arbitrarily low points of the lower side below it. -/
theorem lowAnchor [Nonempty X] (priv : PrivateTriangles M)
    (disj : ∀ Q : Frame M, Set.Finite {x | P.forward.H x ∧ Q.forward.H x} →
      ∀ x, P.W x → ¬ Q.W x)
    (full : FullInto M P.W P.forward.L) :
    ∃ y, P.W y ∧ SparseAt M P.W y ∧ ∀ F : Finset X,
      ∃ l, P.forward.L l ∧ M.L l y = 3 ∧ ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := by
  have star := starOfRich M priv P.richW
  have none := notNestedOfPrivate M priv
  obtain ⟨e⟩ := ‹Nonempty X›
  obtain ⟨a,wa,_,ia⟩ := P.centreAway none e
  obtain ⟨b,wb,ne,ib⟩ := P.centreAway none a
  have nr : ¬ Red (M.L b a) := by
    intro ba
    have leaf := P.sparseNeighbour star wb ib wa ba
    exact ia ((Set.finite_singleton b).subset fun u hu ↦ leaf u hu.1 hu.2)
  have nz := mt (M.eq_zero_iff b a).mp ne
  have bound : M.L b a < 5 := M.lt _ _
  have blue : M.L b a = 3 ∨ M.L b a = 4 := by unfold Red at nr; omega
  have pair : ∃ q p, P.W q ∧ P.W p ∧ M.L q p = 3 ∧
      Set.Infinite {t | P.W t ∧ Red (M.L p t)} := by
    rcases blue with u | v
    · exact ⟨b,a,wb,wa,u,ia⟩
    · exact ⟨a,b,wa,wb,flip M (.inr rfl) v,ib⟩
  obtain ⟨q,p,wq,wp,qp,inf⟩ := pair
  obtain ⟨y,wy,py⟩ := inf.nonempty
  have leaf := P.sparseNeighbour star wp inf wy py
  exact ⟨y,wy,(Set.finite_singleton p).subset fun u hu ↦ leaf u hu.1 hu.2,
    P.lowAtCentre none star disj full wq wp qp inf py⟩

end RACatalog.S0N2.RA79.Frame
