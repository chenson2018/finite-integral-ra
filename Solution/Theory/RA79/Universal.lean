/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.ExtremeLeaves

/-!
# Red adjacency to an entire side in 79₈₃

When a sign cannot be realized arbitrarily high outside L, a final
segment of the signed neighbourhood lies in L. Every point there must
be red to all of H. A blue comparison would give a still later point
of that sign in H or in the wall.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} (M : code.Rep X)

/-- On a single signed neighbourhood, highness over any finite set
holds throughout a final segment of the blue order. -/
theorem highTail (p : X) {d : ℕ} (rd : Red d) (F : Finset X) :
    ∃ a, M.L p a = d ∧ ∀ h, M.L p h = d → M.L a h = 3 →
      ∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3 := by
  classical
  have pick (t) : ∃ z, p ≠ t → M.L p z = d ∧ M.L t z = 3 := by
    by_cases e : p = t
    · exact ⟨p,fun n ↦ (n e).elim⟩
    obtain ⟨z,pz,tz⟩ := bracket M rd (.inl rfl) e
    exact ⟨z,fun _ ↦ ⟨pz,tz⟩⟩
  choose z lab using pick
  obtain ⟨a,pa,hi⟩ := extreme M rd (.inl rfl) p (F.image z)
  refine ⟨a,pa,fun h ph ah t ft ↦ ?_⟩
  by_cases e : p = t
  · subst t
    exact .inl (ph.symm ▸ rd)
  obtain ⟨pz,tz⟩ := lab t e
  have za := (hi _ (Finset.mem_image_of_mem z ft)).resolve_left (comparable M rd pz pa)
  have zh := step M (.inl rfl) za ah (comparable M rd pz ph)
  exact or_iff_not_imp_left.mpr (step M (.inl rfl) tz zh)

namespace Frame

variable {M} (P : Frame M)

def Universal (u : X) := P.forward.L u ∧ ∀ v, P.forward.H v → Red (M.L u v)

theorem universalTail (fail : ¬ P.HighAvailable) :
    ∃ p a, P.W p ∧ Red (M.L p a) ∧
      ∀ h, M.L p h = M.L p a → M.L a h = 3 → P.Universal h := by
  classical
  unfold HighAvailable at fail
  push Not at fail
  obtain ⟨p,y,wp,_,py,F,no⟩ := fail
  obtain ⟨a,pa,bound⟩ := highTail M p py F
  have inside (h) (ph : M.L p h = M.L p y) (ah : M.L a h = 3) : P.forward.L h := by
    apply (P.forward.cover h).resolve_right
    intro m
    obtain ⟨t,ft,r,b⟩ := no h m ph
    exact b ((bound h ph ah t ft).resolve_left r)
  refine ⟨p,a,wp,pa.symm ▸ py,fun h e ah ↦ ?_⟩
  have ph := e.trans pa
  have lh := inside h ph ah
  refine ⟨lh,fun v hv ↦ ?_⟩
  by_contra nr
  have hv' : M.L h v = 3 := by
    have n4 : M.L h v ≠ 4 := fun q ↦ P.forward.cut v h hv lh (flip M (.inr rfl) q)
    have ne : M.L h v ≠ 0 := by
      intro eq
      have m := (M.eq_zero_iff _ _).mp eq
      subst v
      change P.f h = 3 at lh
      change P.f h = 4 at hv
      omega
    have b : M.L h v < 5 := M.lt _ _
    unfold Red at nr
    omega
  have pv : p ≠ v := by
    rintro rfl
    have r := P.fw _ wp
    change P.f p = 4 at hv
    unfold Red at r
    omega
  obtain ⟨k,pk,vk⟩ := bracket M py (.inl rfl) pv
  have hk := step M (.inl rfl) hv' vk (comparable M py ph pk)
  have ak := step M (.inl rfl) ah hk (comparable M py pa pk)
  exact P.forward.cut v k hv (inside k pk ak) vk

/-- Adjacency to a point universal over H excludes the same sign
into H. Each contact of that sign outside L lies in the wall. -/
theorem missed {u z : X} (hu : P.Universal u) (zu : Red (M.L z u)) :
    ∀ t, P.forward.H t → M.L z t ≠ M.L z u :=
  fun _ ht e ↦ comparable M zu rfl e (hu.2 _ ht)

theorem degreeOfMiss {z : X} {d} (rd : Red d)
    (no : ∀ t, P.forward.H t → M.L z t ≠ d) :
    Set.Infinite {t | P.W t ∧ M.L z t = d} := by
  classical
  intro fin
  obtain ⟨t,out,zt,nl⟩ := (P.forward.escape fin.toFinset z rd).2
  have wt := ((P.forward.cover t).resolve_left nl).resolve_left (fun h ↦ no _ h zt)
  exact out (fin.mem_toFinset.mpr ⟨wt,zt⟩)

/-- A centre with a leaf of finite degree has a blue successor in H. -/
private theorem upperPoint (sparse : P.SparseFrame) {z : X} (wz : P.W z)
    {d : ℕ} (rd : Red d) (inf : Set.Infinite {t | P.W t ∧ M.L z t = d})
    (F : Finset X) :
    ∃ h, P.forward.H h ∧ M.L z h = 3 ∧ ∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3 := by
  obtain ⟨s,ws,zs⟩ := inf.nonempty
  have inf' : ¬ SparseAt M P.W z := fun fin ↦ inf
    (Set.Finite.subset fin (fun _ t ↦ ⟨t.1,t.2.symm ▸ rd⟩))
  have finite := P.finiteNeighbour sparse wz inf' ws (zs.symm ▸ rd)
  have r : Red (M.L z s) := zs.symm ▸ rd
  obtain ⟨h,a,e,hi⟩ := (BlueDual.reflect P).belowEdge ((BlueDual.sparse P s).mpr finite)
    ((BlueDual.red _).mpr (reverseRed M r)) F
  refine ⟨h,(BlueDual.low P h).mp a,
    flip M (.inr rfl) ((BlueDual.invol _).symm.trans (congrArg BlueDual.swap e)),fun t m ↦ ?_⟩
  exact (hi t m).imp (BlueDual.red _).mp
    (fun eq ↦ (BlueDual.invol _).symm.trans (congrArg BlueDual.swap eq))

/-- Under the sparsity hypotheses, there is no universal final segment
of a signed neighbourhood at a wall point. Two points u,v in such
a segment give a second centre z above v. A wall neighbour y of the original
centre p would then satisfy v < z < h < y < v, forcing y red to z.
We may avoid any finite set of such common neighbours. -/
theorem highAvailableOfSparse (sparse : P.SparseFrame) : P.HighAvailable := by
  classical
  by_contra fail
  obtain ⟨p,a,wp,pa,tail⟩ := P.universalTail fail
  have ne : p ≠ a := by rintro rfl; rw [M.L_self] at pa; unfold Red at pa; omega
  obtain ⟨v,pv,av⟩ := bracket M pa (.inl rfl) ne
  have hv := tail v pv av
  have pr : Red (M.L p v) := pv.symm ▸ pa
  have missP := P.missed hv pr
  have np : p ≠ v := by rintro rfl; rw [M.L_self] at pr; unfold Red at pr; omega
  obtain ⟨u,pu,vu⟩ := bracket M pa (.inl rfl) np
  have hu := tail u pu (step M (.inl rfl) av vu (comparable M pa rfl pu))
  obtain ⟨d,rd,miss⟩ := P.forward.low _ hu.1
  have uv : u ≠ v := by rintro rfl; rw [M.L_self] at vu; omega
  obtain ⟨z,uz,vz⟩ := bracket M rd (.inl rfl) uv
  have wz := ((P.forward.cover _).resolve_left (fun l ↦ miss _ l uz)).resolve_left (by
    intro t
    have := hv.2 z t
    unfold Red at this
    omega)
  have zu := reverseRed M (uz.symm ▸ rd : Red (M.L u z))
  have pz : p ≠ z := by
    rintro rfl
    have := flip M (.inl rfl) vz
    unfold Red at pr
    omega
  have fin := sparse.few p z wp wz pz
  obtain ⟨h,hh,zh,hi⟩ := P.upperPoint sparse wz zu (P.degreeOfMiss zu (P.missed hu zu))
    fin.toFinset
  have ph : p ≠ h := by
    rintro rfl
    have := P.fw _ wp
    change P.f p = 4 at hh
    unfold Red at this
    omega
  obtain ⟨y,py,hy⟩ := bracket M pr (.inl rfl) ph
  have nl : ¬ P.forward.L y := fun ly ↦ P.forward.cut _ _ hh ly hy
  have wy := ((P.forward.cover _).resolve_left nl).resolve_left (fun t ↦ missP _ t py)
  have yv : M.L y v = 3 := by
    have nr := comparable M pr py (show M.L p v = M.L p v from rfl)
    have nz : M.L y v ≠ 0 := fun e ↦ nl (((M.eq_zero_iff _ _).mp e).symm ▸ hv.1)
    have n4 : M.L y v ≠ 4 := by
      intro e
      have ay := step M (.inl rfl) av (flip M (.inr rfl) e) (comparable M pa rfl (py.trans pv))
      exact nl (tail y (py.trans pv) ay).1
    have b : M.L y v < 5 := M.lt _ _
    unfold Red at nr
    omega
  have yz := diagonal M (.inl rfl) yv vz zh hy
  have bad := hi y (fin.mem_toFinset.mpr ⟨wy,py.symm ▸ pr,reverseRed M yz⟩)
  have := flip M (.inl rfl) hy
  unfold Red at bad
  omega

theorem lowAvailableOfSparse (sparse : P.SparseFrame) : P.LowAvailable :=
  P.dualAvailableHigh.mp ((BlueDual.reflect P).highAvailableOfSparse (P.reflectedSparse sparse))

theorem notSparse [Nonempty X] : ¬ P.SparseFrame := fun s ↦
  P.noBothAvailable s (P.lowAvailableOfSparse s) (P.highAvailableOfSparse s)

include P in
theorem notPrivate [Nonempty X] (priv : PrivateTriangles M) : False := by
  have none := notNestedOfPrivate M priv
  refine P.notSparse ⟨thinPairsOfRich M priv P.richW,?_,
    fun ⟨T,t⟩ ↦ none ⟨_,T,P.colourRich (.inl rfl),t⟩,
    fun ⟨T,t⟩ ↦ none ⟨_,T,P.colourRich (.inr rfl),t⟩⟩
  intro x y wx wy xy
  rcases starOfRich M priv P.richW x y wx wy xy with a | a
  · exact .inl ((Set.finite_singleton y).subset fun _ h ↦ a _ h.1 h.2)
  · exact .inr ((Set.finite_singleton x).subset fun _ h ↦ a _ h.1 h.2)

end Frame

end RACatalog.S0N2.RA79
