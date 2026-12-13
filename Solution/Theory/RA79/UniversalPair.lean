/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.UniversalDegree
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Adjacent centres from a universal tail in 79₈₃

If an internal wall sign cannot be realized high outside the lower
class, take an upper extreme h and a wall point y above it. Their red
neighbourhoods together cover infinitely many wall neighbours of a
single universal point u. In the limit y can cover only finitely many
of these, unless there is nesting within the wall.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

open Filter

variable {X : Type*} {M : code.Rep X} (P : Frame M)

/-- Transfer a covering by two red neighbourhoods to a rich set.
The points y in the wall can cover only finitely many of T in the
limit, since every finite sample of those points has fresh common
neighbours in the wall. -/
theorem upperCover (thin : ¬ NestedIn M P.W)
    {T : X → Prop} (wall : ∀ t, T t → P.W t)
    (supply : ∀ F : Finset X, ∃ h y, P.forward.H h ∧ P.W y ∧ h ∉ F ∧ y ∉ F ∧
      ∀ t ∈ F, T t → Red (M.L t h) ∨ Red (M.L t y)) :
    ∃ A, Rich M A ∧ (∀ u, P.Universal u → A u) ∧ Set.Finite {t | T t ∧ ¬ A t} := by
  classical
  choose h y high wy oh oy cov using supply
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have large (F : Finset X) : ∀ᶠ D in f, F ⊆ D :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  let A := fun t ↦ ∀ᶠ D in f, Red (M.L t (h D))
  have rich : Rich M A := by
    intro F
    have all : ∀ᶠ D in f, ∀ t ∈ F, A t → Red (M.L t (h D)) :=
      (eventually_all_finset F).mpr fun t _ ↦ by
        by_cases a : A t
        · exact (show ∀ᶠ D in f, Red (M.L t (h D)) from a).mono fun _ r _ ↦ r
        · exact Eventually.of_forall fun _ e ↦ (a e).elim
    obtain ⟨D,s,r⟩ := ((large F).and all).exists
    exact ⟨h D,fun e ↦ oh D (s e),r⟩
  refine ⟨A,rich,fun u a ↦ Eventually.of_forall fun D ↦ a.2 _ (high D),?_⟩
  by_contra inf
  apply thin
  refine ⟨_,fun t b ↦ wall t b.1,inf,fun F ↦ ?_⟩
  have all : ∀ᶠ D in f, ∀ t ∈ F, T t ∧ ¬ A t → ¬ Red (M.L t (h D)) :=
    (eventually_all_finset F).mpr fun t _ ↦ by
      by_cases a : A t
      · exact Eventually.of_forall fun _ e ↦ (e.2 a).elim
      · have r : ∀ᶠ D in f, ¬ Red (M.L t (h D)) :=
          Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp a)
        exact r.mono fun _ n _ ↦ n
  obtain ⟨D,s,r⟩ := ((large F).and all).exists
  exact ⟨y D,fun e ↦ oy D (s e),wy D,fun t ft b ↦
    (cov D t (s ft) b.1).resolve_left (r t ft b)⟩

/-- Take u on the universal tail. For every later v there is a wall
neighbour z of u above v, by taking the sign missing from u into L.
Any high point of H sees z in red or forces its successor y below
the tail to see z in red. -/
theorem coverOfFailure (thin : ¬ NestedIn M P.W) (fail : ¬ P.HighAvailable) :
    ∃ A u, Rich M A ∧ (∀ t, P.Universal t → A t) ∧ P.Universal u ∧
      Set.Infinite {z | P.W z ∧ A z ∧ Red (M.L u z)} := by
  classical
  obtain ⟨p,a,wp,pa,tail⟩ := P.universalTail fail
  have : Nonempty X := ⟨p⟩
  have ne : p ≠ a := by rintro rfl; rw [M.L_self] at pa; unfold Red at pa; omega
  obtain ⟨u,pu,au⟩ := bracket M pa (.inl rfl) ne
  have hu := tail u pu au
  have miss := P.missed hu (pu.symm ▸ pa : Red (M.L p u))
  obtain ⟨d,rd,no⟩ := P.forward.low u hu.1
  let T := fun z ↦ P.W z ∧ M.L u z = d ∧ ∃ v, M.L p v = M.L p a ∧ M.L a v = 3 ∧ M.L v z = 3
  have inf : Set.Infinite {z | T z} := by
    intro fin
    obtain ⟨v,pv,hi⟩ := extreme M pa (.inl rfl) p (insert u fin.toFinset)
    have uv := (hi u (by simp)).resolve_left (comparable M pa pu pv)
    have av := step M (.inl rfl) au uv (comparable M pa rfl pv)
    have hv := tail v pv av
    have diff : u ≠ v := by rintro rfl; rw [M.L_self] at uv; omega
    obtain ⟨z,uz,vz⟩ := bracket M rd (.inl rfl) diff
    have wz := ((P.forward.cover _).resolve_left (fun l ↦ no _ l uz)).resolve_left (by
      intro t
      have := hv.2 z t
      unfold Red at this
      omega)
    have hz := hi z (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ⟨wz,uz,v,pv,av,vz⟩))
    have := flip M (.inl rfl) vz
    unfold Red at hz
    omega
  have supply (F : Finset X) : ∃ h y, P.forward.H h ∧ P.W y ∧ h ∉ F ∧ y ∉ F ∧
      ∀ z ∈ F, T z → Red (M.L z h) ∨ Red (M.L z y) := by
    obtain ⟨_,h,_,hh,_,_,hi⟩ := P.forward.extremes F
    have ph : p ≠ h := by
      rintro rfl
      have := P.fw _ wp
      change P.f p = 4 at hh
      unfold Red at this
      omega
    obtain ⟨y,py,hy⟩ := bracket M pa (.inl rfl) ph
    have nl : ¬ P.forward.L y := fun ly ↦ P.forward.cut _ _ hh ly hy
    have wy := ((P.forward.cover y).resolve_left nl).resolve_left
      (fun t ↦ miss _ t (py.trans pu.symm))
    refine ⟨h,y,hh,wy,fun e ↦ ?_,fun e ↦ ?_,fun z fz t ↦ ?_⟩
    · have := hi h e
      rw [M.L_self] at this
      unfold Red at this
      omega
    · have := hi y e
      have := flip M (.inl rfl) hy
      unfold Red at *
      omega
    obtain ⟨_,_,v,pv,av,vz⟩ := t
    have hv := tail v pv av
    have yv : M.L y v = 3 := by
      have nr := comparable M pa py pv
      have nz : M.L y v ≠ 0 := fun e ↦ nl (((M.eq_zero_iff _ _).mp e).symm ▸ hv.1)
      have n4 : M.L y v ≠ 4 := by
        intro e
        have ay := step M (.inl rfl) av (flip M (.inr rfl) e) (comparable M pa rfl py)
        exact nl (tail y py ay).1
      have b : M.L y v < 5 := M.lt _ _
      unfold Red at nr
      omega
    exact (hi z fz).imp_right fun zh ↦ diagonal M (.inl rfl) zh hy yv vz
  obtain ⟨A,r,all,fin⟩ := P.upperCover thin (T := T) (fun _ t ↦ t.1) supply
  refine ⟨A,u,r,all,hu,(inf.sdiff fin).mono ?_⟩
  rintro z ⟨tz,out⟩
  exact ⟨tz.1,Classical.byContradiction fun n ↦ out ⟨tz,n⟩,tz.2.1.symm ▸ rd⟩

/-- There is even a point adjacent to infinitely many centres in
the same rich set. -/
theorem neighboursOfFailure (s : P.FiniteLinks) (fail : ¬ P.HighAvailable) :
    ∃ A u, Rich M A ∧ A u ∧ Set.Infinite {z | z ∈ Centres M A ∧ Red (M.L u z)} := by
  obtain ⟨A,u,r,all,hu,inf⟩ := P.coverOfFailure s.wall fail
  refine ⟨A,u,r,all _ hu,(inf.sdiff (P.highFinite s)).mono ?_⟩
  rintro z ⟨⟨wz,az,uz⟩,nh⟩
  refine ⟨⟨az,fun fin ↦ ?_⟩,uz⟩
  exact P.universalDegree wz hu (reverseRed M uz) nh
    (Set.Finite.subset fin fun _ t ↦ ⟨all _ t.1,t.2⟩)

theorem neighboursOfInfinite (s : P.FiniteLinks) (inf : (Centres M P.W).Infinite) :
    ∃ A u, Rich M A ∧ A u ∧ Set.Infinite {z | z ∈ Centres M A ∧ Red (M.L u z)} := by
  by_cases h : P.HighAvailable
  · have low : ¬ P.LowAvailable := fun l ↦ inf (P.completeWall s l h).1
    obtain ⟨A,u,r,a,i⟩ := (BlueDual.reflect P).neighboursOfFailure
      (P.reflectedFiniteLinks s) (mt P.dualAvailableHigh.mp low)
    exact ⟨A,u,(BlueDual.rich M).mp r,a,by
      simpa only [Centres,SparseAt,BlueDual.dual,BlueDual.red] using i⟩
  exact P.neighboursOfFailure s h

end RACatalog.S0N2.RA79.Frame

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- Unless there is nesting, infinitely many vertices in one rich set
belong to edges joining two points of infinite internal degree. -/
theorem linkedOrNested [Nonempty X] :
    Nested M ∨ ∃ A, Rich M A ∧ (LinkedCentres M A).Infinite := by
  classical
  by_cases n : Nested M
  · exact .inl n
  right
  obtain ⟨root⟩ := ‹Nonempty X›
  obtain ⟨P,_⟩ := avoidSign M root (.inl rfl)
  have ex : ∃ Q : Frame M, (Centres M Q.W).Infinite := by
    by_cases fin : (Centres M P.W).Finite
    · obtain ⟨Q,_,i⟩ := P.otherCentres n fin
      exact ⟨Q,i⟩
    exact ⟨P,fin⟩
  obtain ⟨Q,i⟩ := ex
  by_cases fin : (LinkedCentres M Q.W).Finite
  · obtain ⟨A,u,r,au,many⟩ := Q.neighboursOfInfinite (Q.finiteLinksOf n fin) i
    have cu : u ∈ Centres M A :=
      ⟨au,fun f ↦ many (Set.Finite.subset f fun _ t ↦ ⟨t.1.1,t.2⟩)⟩
    exact ⟨A,r,fun f ↦ many (f.subset fun _ t ↦ ⟨t.1,u,cu,reverseRed M t.2⟩)⟩
  exact ⟨_,Q.richW,fin⟩

theorem adjacentOrNested [Nonempty X] :
    Nested M ∨ ∃ A, Rich M A ∧ AdjacentCentres M A := by
  rcases linkedOrNested M with n | ⟨A,r,i⟩
  · exact .inl n
  obtain ⟨x,cx,y,cy,xy⟩ := i.nonempty
  exact .inr ⟨A,r,x,y,cx,cy,xy⟩

theorem catalogAdjacentOrNested {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    Nested R ∨ ∃ A, Rich R A ∧ AdjacentCentres R A := by
  have : Nonempty X := ⟨root⟩
  exact adjacentOrNested _

end RACatalog.S0N2.RA79
