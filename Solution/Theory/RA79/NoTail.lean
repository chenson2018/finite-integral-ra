/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.ThinHalf

/-!
# Universal tails force nesting in 79₈₃

Fix u on the universal tail and a red sign missing there in L.
Consider all points x of that sign at u lying above some member of
the tail. They form an infinite subset of the wall. Any sufficiently
high point h of that sign in H lies above every tested x. Taking y above
h with the sign of the tail puts y in the wall below the entire tail,
so each tested x is red to y by the blue square. This would give nesting.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P Q : Frame M)

/-- The sign missing in L at u cannot occur arbitrarily high in H. -/
private theorem noHighAtTail (n : ¬ Nested M) {p a u : X}
    (wp : P.W p) (pa : Red (M.L p a))
    (tail : ∀ x, M.L p x = M.L p a → M.L a x = 3 → P.Universal x)
    (pu : M.L p u = M.L p a) (au : M.L a u = 3)
    {d} (rd : Red d) (no : ∀ x, P.forward.L x → M.L u x ≠ d) :
    ∃ F : Finset X, ∀ h, P.forward.H h →
      (∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3) → M.L u h ≠ d := by
  classical
  by_contra! bad
  let Z (x) := M.L u x = d ∧ ∃ v, M.L p v = M.L p a ∧ M.L a v = 3 ∧ M.L v x = 3
  have sub (x) (r : Z x) : P.W x := by
    obtain ⟨ux,v,pv,av,vx⟩ := r
    refine ((P.forward.cover x).resolve_left fun lx ↦ no x lx ux).resolve_left ?_
    intro hx
    have t := (tail v pv av).2 x hx
    unfold Red at t
    omega
  have inf : Set.Infinite {x | Z x} := by
    intro fin
    obtain ⟨v,pv,hi⟩ := extreme M pa (.inl rfl) p (insert a (insert u fin.toFinset))
    have av := (hi a (by simp)).resolve_left (comparable M pa rfl pv)
    have uv : u ≠ v := by
      rintro rfl
      have := hi u (by simp)
      rw [M.L_self] at this
      unfold Red at this
      omega
    obtain ⟨x,ux,vx⟩ := bracket M rd (.inl rfl) uv
    have e : x ∈ fin.toFinset := fin.mem_toFinset.mpr ⟨ux,v,pv,av,vx⟩
    have t := hi x (by simp [e])
    have := flip M (.inl rfl) vx
    unfold Red at t
    omega
  apply n
  refine ⟨P.W,Z,P.richW,sub,inf,?_⟩
  intro F
  obtain ⟨h,hh,high,uh⟩ := bad F
  have ph : p ≠ h := by
    rintro rfl
    have := P.fw _ wp
    change P.f p = 4 at hh
    unfold Red at this
    omega
  obtain ⟨y,py,hy⟩ := bracket M pa (.inl rfl) ph
  have nl : ¬ P.forward.L y := fun ly ↦ P.forward.cut _ _ hh ly hy
  have wy := ((P.forward.cover y).resolve_left nl).resolve_left
    (fun t ↦ P.missed (tail u pu au) (pu.symm ▸ pa : Red (M.L p u)) _ t (py.trans pu.symm))
  refine ⟨y,?_,wy,?_⟩
  · intro fy
    have t := high y fy
    have := flip M (.inl rfl) hy
    unfold Red at t
    omega
  rintro x fx ⟨ux,v,pv,av,vx⟩
  have yv : M.L y v = 3 := by
    have nr := comparable M pa py pv
    have nz : M.L y v ≠ 0 := fun e ↦ nl (((M.eq_zero_iff _ _).mp e).symm ▸ (tail v pv av).1)
    have n4 : M.L y v ≠ 4 := by
      intro e
      have ay := step M (.inl rfl) av (flip M (.inr rfl) e) (comparable M pa rfl py)
      exact nl (tail y py ay).1
    have b : M.L y v < 5 := M.lt _ _
    unfold Red at nr
    omega
  have xh := (high x fx).resolve_left (comparable M rd ux uh)
  exact diagonal M (.inl rfl) xh hy yv vx

private theorem highAtTailOfNoNested (n : ¬ Nested M) {p a u : X}
    (wp : P.W p) (pa : Red (M.L p a))
    (tail : ∀ x, M.L p x = M.L p a → M.L a x = 3 → P.Universal x)
    (pu : M.L p u = M.L p a) (au : M.L a u = 3) (T : Finset X) :
    ∃ z, P.W z ∧ M.L u z = M.L u p ∧ ∀ t ∈ T, Red (M.L t z) ∨ M.L t z = 3 := by
  classical
  have hu := tail u pu au
  have pr : Red (M.L p u) := pu.symm ▸ pa
  obtain ⟨d,rd,no⟩ := P.forward.low u hu.1
  obtain ⟨F,see⟩ := P.noHighAtTail n wp pa tail pu au rd no
  have du : d = M.L u p := by
    obtain ⟨c,rc,miss⟩ := P.wall _ wp
    obtain ⟨E,bound⟩ := P.forward.control rc miss
    obtain ⟨h,ph,hi⟩ := extreme M rc (.inl rfl) p (E ∪ F)
    have hh := ((bound h ph).2 fun t e ↦ hi t (Finset.mem_union_left _ e)).1
    have uh := hu.2 _ hh
    have neq := see _ hh (fun t e ↦ hi _ (Finset.mem_union_right _ e))
    have neq' : M.L u h ≠ M.L u p := fun eq ↦
      comparable M (reverseRed M pr) rfl eq (ph.symm ▸ rc)
    have := reverseRed M pr
    unfold Red at *
    omega
  obtain ⟨z,uz,hi⟩ := extreme M rd (.inl rfl) u (F ∪ T)
  refine ⟨z,((P.forward.cover z).resolve_left (fun l ↦ no _ l uz)).resolve_left ?_,
    uz.trans du,fun t e ↦ hi _ (Finset.mem_union_right _ e)⟩
  intro hz
  exact see z hz (fun t e ↦ hi t (Finset.mem_union_left _ e)) uz

private theorem noTailTransfer (n : ¬ Nested M) {p a : X}
    (pa : Red (M.L p a))
    (tail : ∀ x, M.L p x = M.L p a → M.L a x = 3 → P.Universal x)
    {h : X}
    (miss : ∀ x, P.forward.H x → ¬ Red (M.L h x))
    (many : ∀ d, Red d → Set.Infinite {x | P.W x ∧ M.L h x = d})
    (realize : ∀ F : Finset X, ∃ l z w, Return M F l z w ∧ P.forward.L l ∧
      P.W z ∧ ¬ Red (M.L h z) ∧ ∀ t ∈ F, M.L t w = Q.f t) : False := by
  classical
  have wh : Set.Finite {x | P.W x ∧ Q.forward.H x} := by
    apply overlap M n P.richW
    intro F
    obtain ⟨_,z,_,r,_,wz,_,e⟩ := realize F
    refine ⟨z,?_,wz,fun t ft a ↦ ((r.sides ft).2 ((e t ft).trans a))⟩
    intro fz
    have := r.high _ fz
    rw [M.L_self] at this
    unfold Red at this
    omega
  have nh : ¬ Q.forward.H h := by
    obtain ⟨_,_,_,r,_,_,b,e⟩ := realize {h}
    have fh := Finset.mem_singleton_self h
    exact fun a ↦ b ((r.sides fh).2 ((e _ fh).trans a))
  have ww : Set.Infinite {x | P.W x ∧ Q.W x} := by
    intro finite
    have fin : Set.Finite {x | P.W x ∧ ¬ Q.forward.L x} := by
      apply (wh.union finite).subset
      exact fun _ t ↦ ((Q.forward.cover _).resolve_left t.2).imp
        (fun u ↦ ⟨t.1,u⟩) (fun w ↦ ⟨t.1,w⟩)
    apply P.noLowerWall Q fin _ miss
    apply ((Q.forward.cover h).resolve_left ?_).resolve_left nh
    intro lh
    obtain ⟨d,rd,no⟩ := Q.forward.low _ lh
    exact many _ rd (fin.subset fun _ a ↦ ⟨a.1,fun l ↦ no _ l a.2⟩)
  have aligned (F : Finset X) : ∃ l z w, Return M F l z w ∧ P.forward.L l ∧
      P.forward.L w ∧ ∀ t ∈ F, M.L t w = Q.f t := by
    by_contra! bad
    apply ww
    apply overlap M n P.richW
    intro D
    obtain ⟨l,z,w,r,ll,_,_,e⟩ := realize (F ∪ D)
    have ret : Return M F l z w :=
      ⟨r.edge,r.up,r.down,fun t m ↦ r.low t (Finset.mem_union_left _ m),
        fun t m ↦ r.high t (Finset.mem_union_left _ m)⟩
    have nl : ¬ P.forward.L w := by
      intro lw
      obtain ⟨t,m,d⟩ := bad l z w ret ll lw
      exact d (e t (Finset.mem_union_left _ m))
    have pw := ((P.forward.cover w).resolve_left nl).resolve_left
      (fun u ↦ P.forward.cut _ _ u ll r.down)
    refine ⟨w,?_,pw,fun t m b ↦ ?_⟩
    · intro wD
      have := r.high w (Finset.mem_union_right _ wD)
      rw [flip M (.inl rfl) r.up] at this
      unfold Red at this
      omega
    rw [e t (Finset.mem_union_right _ m)]
    exact Q.fw t b
  have ll : Set.Finite {x | P.forward.L x ∧ Q.forward.L x} := by
    apply overlap M n (P.colourRich (.inl rfl))
    intro F
    obtain ⟨l,_,_,r,ll,_,e⟩ := aligned F
    refine ⟨l,?_,ll,fun t ft a ↦ (r.sides ft).1 ((e _ ft).trans a)⟩
    intro fl
    have := r.low _ fl
    rw [M.L_self] at this
    unfold Red at this
    omega
  have lw : Set.Finite {x | P.forward.L x ∧ Q.W x} := by
    apply overlap M n (P.colourRich (.inl rfl))
    intro F
    obtain ⟨_,_,w,r,_,lw,e⟩ := aligned F
    refine ⟨w,?_,lw,fun t ft a ↦ by rw [e t ft]; exact Q.fw _ a⟩
    intro fw
    have bad := r.high _ fw
    rw [flip M (.inl rfl) r.up] at bad
    unfold Red at bad
    omega
  have cut (x) (hx : P.forward.H x) (lx : Q.forward.L x) : False := by
    obtain ⟨_,_,w,_,_,pw,e⟩ := aligned {x}
    exact P.forward.cut _ _ hx pw ((e _ (Finset.mem_singleton_self x)).trans lx)
  have lh : Set.Finite {x | P.forward.L x ∧ ¬ Q.forward.H x} := by
    apply (ll.union lw).subset
    rintro x ⟨l,v⟩
    rcases Q.forward.cover x with u|u|u
    · exact .inl ⟨l,u⟩
    · exact (v u).elim
    · exact .inr ⟨l,u⟩
  have hs : Set.Finite {x | Q.forward.H x ∧ P.forward.H x} := by
    apply overlap M n (Q.colourRich (.inr rfl))
    intro F
    obtain ⟨u,pu,hi⟩ := extreme M pa (.inl rfl) p (insert a (lh.toFinset ∪ F))
    have hu := tail u pu ((hi a (by simp)).resolve_left (comparable M pa rfl pu))
    have out : u ∉ lh.toFinset ∪ F := by
      intro m
      have := hi _ (Finset.mem_insert_of_mem m)
      rw [M.L_self] at this
      unfold Red at this
      omega
    exact ⟨u,fun m ↦ out (Finset.mem_union_right _ m),
      Classical.byContradiction fun m ↦ out
        (Finset.mem_union_left _ (lh.mem_toFinset.mpr ⟨hu.1,m⟩)),
      fun x _ px ↦ reverseRed M (hu.2 x px)⟩
  apply ww
  apply P.finiteOfCrossing Q
  · apply (hs.union wh).subset
    rintro x ⟨u,v⟩
    exact ((P.forward.cover x).resolve_left v).imp (fun a ↦ ⟨u,a⟩) (fun b ↦ ⟨b,u⟩)
  apply ll.subset
  rintro x ⟨u,v⟩
  exact ⟨(P.forward.cover x).resolve_right (fun t ↦ cut x (t.resolve_right v) u),u⟩

/-- A final segment of a signed neighbourhood in L cannot consist entirely
of points red to H unless nesting occurs. -/
theorem noUniversalTail (n : ¬ Nested M) {p a : X}
    (wp : P.W p) (pa : Red (M.L p a))
    (tail : ∀ x, M.L p x = M.L p a → M.L a x = 3 → P.Universal x) : False := by
  classical
  have : Nonempty X := ⟨p⟩
  have ne : p ≠ a := by rintro rfl; rw [M.L_self] at pa; unfold Red at pa; omega
  obtain ⟨u,pu,au⟩ := bracket M pa (.inl rfl) ne
  have up := reverseRed M (pu.symm ▸ pa : Red (M.L p u))
  have np : p ≠ u := by rintro rfl; rw [M.L_self] at up; unfold Red at up; omega
  obtain ⟨v,pv,uv⟩ := bracket M pa (.inl rfl) np
  have av := step M (.inl rfl) au uv (comparable M pa rfl pv)
  have diff : u ≠ v := by rintro rfl; rw [M.L_self] at uv; omega
  obtain ⟨h,_,uh,miss,many⟩ := P.distinguish (tail _ pu au) (tail _ pv av) diff
    (comparable M pa pu pv) up
  have pick (F : Finset X) : ∃ l z w, Return M F l z w ∧ P.forward.L l ∧
      P.W z ∧ ¬ Red (M.L h z) := by
    obtain ⟨z,wz,uz,hi⟩ := P.highAtTailOfNoNested n wp pa tail pu au F
    obtain ⟨d,rd,no⟩ := P.wall _ wz
    obtain ⟨E,rule⟩ := P.forward.control rd no
    obtain ⟨l,zl,lo⟩ := extreme M rd (.inr rfl) z (E ∪ F)
    have ll := ((rule _ zl).1 (fun _ e ↦ lo _ (Finset.mem_union_left _ e))).1
    have r : Red (M.L z l) := zl.symm ▸ rd
    obtain ⟨w,zw,wl⟩ := middle M (.inl rfl) r
    exact ⟨l,z,w,⟨reverseRed M r,zw,wl,fun _ e ↦ lo _ (Finset.mem_union_right _ e),hi⟩,
      ll,wz,comparable M up uh uz⟩
  choose l z w ret ll wz blue using pick
  obtain ⟨Q,hit⟩ := frameOfReturns M l z w ret
  apply P.noTailTransfer Q n pa tail miss many
  intro F
  obtain ⟨D,s,e⟩ := hit F
  exact ⟨_,_,_,⟨(ret D).edge,(ret D).up,(ret D).down,
    fun _ f ↦ (ret D).low _ (s f),fun _ f ↦ (ret D).high _ (s f)⟩,ll D,wz D,blue D,e⟩

/-- Every sign occurring on a red wall edge reaches points arbitrarily
high outside L when nesting is absent. -/
theorem highAvailableOfNoNested (n : ¬ Nested M) : P.HighAvailable := by
  by_contra fail
  obtain ⟨_,_,wp,pa,tail⟩ := P.universalTail fail
  exact P.noUniversalTail n wp pa tail

theorem lowAvailableOfNoNested (n : ¬ Nested M) : P.LowAvailable :=
  P.dualAvailableHigh.mp
    ((BlueDual.reflect P).highAvailableOfNoNested (mt (BlueDual.nested M).mp n))

end RACatalog.S0N2.RA79.Frame
