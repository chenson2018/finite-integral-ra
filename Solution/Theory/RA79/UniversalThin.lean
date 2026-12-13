/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.ThinCuts
public import Solution.Theory.RA79.Signed

/-!
# Thin pairs and a universal tail in 79₈₃

If a final segment of a signed neighbourhood in the wall is universal,
a suitable return gives another frame. Its upper class contains almost
the entire old lower class. The key exclusion concerns a middle point
in the old wall, which would put almost the whole wall in the new lower
class instead.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} {M : code.Rep X}

namespace Frame

variable (P Q : Frame M)

/-- Every point above the universal tail inside the wall sees every
sufficiently high point of the upper class in red. -/
private theorem highMeets (few : ThinPairs M P.W) {p a v z : X}
    (wp : P.W p) (pa : Red (M.L p a))
    (tail : ∀ x, M.L p x = M.L p a → M.L a x = 3 → P.Universal x)
    (pv : M.L p v = M.L p a) (av : M.L a v = 3) (wz : P.W z) (vz : M.L v z = 3) :
    ∃ F : Finset X, ∀ h, P.forward.H h →
      (∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3) → Red (M.L z h) := by
  classical
  have hv := tail v pv av
  have pr : Red (M.L p v) := pv.symm ▸ pa
  have diff : p ≠ z := by
    rintro rfl
    have := flip M (.inl rfl) vz
    unfold Red at pr
    omega
  have fin := few p z wp wz diff
  refine ⟨insert z fin.toFinset,fun h hh high ↦ ?_⟩
  have ph : p ≠ h := by
    rintro rfl
    have := P.fw _ wp
    change P.f p = 4 at hh
    unfold Red at this
    omega
  obtain ⟨y,py,hy⟩ := bracket M pa (.inl rfl) ph
  have nl : ¬ P.forward.L y := fun ly ↦ P.forward.cut _ _ hh ly hy
  have wy := ((P.forward.cover y).resolve_left nl).resolve_left
    (fun t ↦ P.missed hv pr _ t (py.trans pv.symm))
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
  by_contra nr
  have zh := (high _ (by simp)).resolve_left nr
  have zy := diagonal M (.inl rfl) zh hy yv vz
  have bad := high y (Finset.mem_insert_of_mem
    (fin.mem_toFinset.mpr ⟨wy,py.symm ▸ pa,zy⟩))
  have := flip M (.inl rfl) hy
  unfold Red at bad
  omega

/-- A neighbour of a universal point misses that sign into the upper
class. Inside the wall every other wall contact therefore has this sign. -/
theorem universalSign {p u t} (wp : P.W p) (hu : P.Universal u)
    (pu : Red (M.L p u)) (wt : P.W t) (pt : Red (M.L p t)) :
    M.L p t = M.L p u := by
  obtain ⟨x,wx,px⟩ := (P.degreeOfMiss pu (P.missed hu pu)).nonempty
  obtain ⟨d,rd,no⟩ := P.wall p wp
  have := no x wx
  have := no t wt
  unfold Red at *
  omega

/-- The opposite sign to the one at p towards the tail gives high wall
contacts at each u on the tail. -/
private theorem highAtTail (few : ThinPairs M P.W) {p a u v : X}
    (wp : P.W p) (pa : Red (M.L p a))
    (tail : ∀ x, M.L p x = M.L p a → M.L a x = 3 → P.Universal x)
    (pu : M.L p u = M.L p a) (au : M.L a u = 3)
    (pv : M.L p v = M.L p a) (av : M.L a v = 3) (uv : u ≠ v)
    (T : Finset X) :
    ∃ z, P.W z ∧ M.L u z = M.L u p ∧ ∀ t ∈ T, Red (M.L t z) ∨ M.L t z = 3 := by
  classical
  have hu := tail u pu au
  have hv := tail v pv av
  have pr : Red (M.L p u) := pu.symm ▸ pa
  obtain ⟨d,rd,no⟩ := P.forward.low u hu.1
  obtain ⟨x,ux,vx⟩ := bracket M rd (.inl rfl) uv
  have wx := ((P.forward.cover x).resolve_left fun lx ↦ no _ lx ux).resolve_left (by
    intro hx
    have := hv.2 x hx
    unfold Red at this
    omega)
  obtain ⟨F,see⟩ := P.highMeets few wp pa tail pv av wx vx
  have du : d = M.L u p := by
    obtain ⟨c,rc,miss⟩ := P.wall _ wp
    obtain ⟨E,bound⟩ := P.forward.control rc miss
    obtain ⟨h,ph,hi⟩ := extreme M rc (.inl rfl) p (E ∪ F)
    have hh := ((bound h ph).2 fun t e ↦ hi t (Finset.mem_union_left _ e)).1
    have uh := hu.2 _ hh
    have xh := see _ hh (fun t e ↦ hi _ (Finset.mem_union_right _ e))
    have neq : M.L u h ≠ d := fun eq ↦ comparable M rd ux eq xh
    have neq' : M.L u h ≠ M.L u p := fun eq ↦
      comparable M (reverseRed M pr) rfl eq (ph.symm ▸ rc)
    have := reverseRed M pr
    unfold Red at *
    omega
  obtain ⟨z,uz,hi⟩ := extreme M rd (.inl rfl) u (F ∪ T)
  refine ⟨z,((P.forward.cover z).resolve_left (fun l ↦ no _ l uz)).resolve_left ?_,
    uz.trans du,fun t e ↦ hi _ (Finset.mem_union_right _ e)⟩
  intro hz
  exact comparable M rd ux uz (see _ hz fun t e ↦ hi _ (Finset.mem_union_left _ e))

/-- A point distinguishing two universal points has both signs
infinitely often in the wall, and neither sign in the upper class. -/
theorem distinguish {u v p} (hu : P.Universal u) (hv : P.Universal v)
    (uv : u ≠ v) (blue : ¬ Red (M.L u v)) (up : Red (M.L u p)) :
    ∃ h, P.forward.H h ∧ M.L u h = M.L u p ∧
      (∀ x, P.forward.H x → ¬ Red (M.L h x)) ∧
      ∀ d, Red d → Set.Infinite {x | P.W x ∧ M.L h x = d} := by
  obtain ⟨h,uh,hv'⟩ := redPath M up uv (fun e ↦ blue (e.symm ▸ up))
  have ph := reverseRed M (uh.symm ▸ up : Red (M.L u h))
  have diff : M.L h u ≠ M.L h v := by
    rw [M.L_conv sound.lawful u h,uh,hv']
    rcases up with e | e <;> rw [e] <;> decide
  have miss (d) (rd : Red d) (x) (hx : P.forward.H x) : M.L h x ≠ d := by
    intro eq
    have a := P.missed hu ph x hx
    have b := P.missed hv (hv'.symm ▸ up : Red (M.L h v)) x hx
    unfold Red at *
    omega
  have many (d) (rd : Red d) := P.degreeOfMiss rd (miss d rd)
  refine ⟨h,?_,uh,fun x hx e ↦ miss _ e _ hx rfl,many⟩
  rcases P.forward.cover h with l|h'|w
  · obtain ⟨d,rd,no⟩ := P.forward.low h l
    have := no u hu.1
    have := no v hv.1
    unfold Red at *
    omega
  · exact h'
  obtain ⟨d,rd,no⟩ := P.wall h w
  obtain ⟨x,wx,hx⟩ := (many d rd).nonempty
  exact (no _ wx hx).elim

/-- A tail in the old lower class and the new upper class is incompatible
with almost all of the old wall lying in the new lower class. -/
private theorem noSharedTail (fin : Set.Finite {x | P.W x ∧ ¬ Q.forward.L x})
    {h d} (rd : Red d) (F : Finset X)
    (bound : ∀ y, M.L h y = d → (∀ t ∈ F, Red (M.L t y) ∨ M.L t y = 3) →
      P.forward.L y ∧ Q.forward.H y) : False := by
  classical
  obtain ⟨a,ha,after⟩ := highTail M h rd F
  obtain ⟨u,hu,top⟩ := extreme M rd (.inl rfl) h F
  obtain ⟨c,rc,no⟩ := P.forward.low u (bound _ hu top).1
  obtain ⟨x,hx,hi⟩ := extreme M rd (.inl rfl) h (insert a (insert u fin.toFinset))
  have ax := (hi a (by simp)).resolve_left (comparable M rd ha hx)
  obtain ⟨_,qx⟩ := bound _ hx (after _ hx ax)
  have ux : u ≠ x := by
    rintro rfl
    have := hi u (by simp)
    rw [M.L_self] at this
    unfold Red at this
    omega
  obtain ⟨z,uz,xz⟩ := bracket M rc (.inl rfl) ux
  have nh : ¬ P.forward.H z := by
    intro hz
    have ne : h ≠ z := by
      rintro rfl
      have := flip M (.inl rfl) xz
      unfold Red at rd
      omega
    obtain ⟨y,hy,zy⟩ := bracket M rd (.inl rfl) ne
    have xy := step M (.inl rfl) xz zy (comparable M rd hx hy)
    have ay := step M (.inl rfl) ax xy (comparable M rd ha hy)
    exact P.forward.cut _ _ hz (bound _ hy (after _ hy ay)).1 zy
  have wz := ((P.forward.cover z).resolve_left (fun l ↦ no _ l uz)).resolve_left nh
  have nz : ¬ Q.forward.L z := fun l ↦ Q.forward.cut _ _ qx l xz
  have := hi z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (fin.mem_toFinset.mpr ⟨wz,nz⟩)))
  have := flip M (.inl rfl) xz
  unfold Red at *
  omega

theorem noLowerWall (fin : Set.Finite {x | P.W x ∧ ¬ Q.forward.L x})
    {h : X} (wh : Q.W h)
    (miss : ∀ x, P.forward.H x → ¬ Red (M.L h x)) : False := by
  classical
  obtain ⟨d,rd,no⟩ := Q.wall h wh
  obtain ⟨E,rule⟩ := Q.forward.control rd no
  refine P.noSharedTail Q fin (h := h) rd (E ∪ fin.toFinset) ?_
  intro x hx hi
  obtain ⟨a,b,_⟩ := (rule x hx).2 (fun _ e ↦ hi _ (Finset.mem_union_left _ e))
  refine ⟨(P.forward.cover x).resolve_right ?_,a⟩
  intro t
  have w := t.resolve_left (fun p ↦ miss x p (hx.symm ▸ rd))
  have := hi x (Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨w,b⟩))
  rw [M.L_self] at this
  unfold Red at this
  omega

/-- A second frame obtained by returns with both the low and middle
point in the old lower class and the high point in the old wall. -/
structure LowerOverlap : Prop where
  ll : Set.Subsingleton {x | P.forward.L x ∧ Q.forward.L x}
  lw : Set.Subsingleton {x | P.forward.L x ∧ Q.W x}
  wh : Set.Subsingleton {x | P.W x ∧ Q.forward.H x}
  cut : ∀ x, P.forward.H x → ¬ Q.forward.L x
  ww : Set.Infinite {x | P.W x ∧ Q.W x}
  isolated : ∃ h, P.forward.H h ∧ Q.W h ∧ ∀ x, P.forward.H x → ¬ Red (M.L h x)
  returns : ∀ F : Finset X, ∃ l z w, Return M F l z w ∧
    P.forward.L l ∧ P.W z ∧ P.forward.L w ∧ ∀ t ∈ F, M.L t w = Q.f t

private theorem transfer (fewW : ThinPairs M P.W) (fewL : ThinPairs M P.forward.L)
    {h : X} (hh : P.forward.H h)
    (miss : ∀ x, P.forward.H x → ¬ Red (M.L h x))
    (many : ∀ d, Red d → Set.Infinite {x | P.W x ∧ M.L h x = d})
    (realize : ∀ F : Finset X, ∃ l z w, Return M F l z w ∧ P.forward.L l ∧
      P.W z ∧ ¬ Red (M.L h z) ∧ ∀ t ∈ F, M.L t w = Q.f t) :
    P.LowerOverlap Q := by
  classical
  have wh : Set.Subsingleton {x | P.W x ∧ Q.forward.H x} := by
    apply ThinPairs.oneMeet fewW
    intro F
    obtain ⟨_,z,_,r,_,wz,_,e⟩ := realize F
    refine ⟨z,?_,wz,fun t ft a ↦ ((r.sides ft).2 ((e t ft).trans a))⟩
    intro fz
    have := r.high _ fz
    rw [M.L_self] at this
    unfold Red at this
    omega
  have nh : ¬ Q.forward.H h := by
    obtain ⟨_,_,_,r,_,_,n,e⟩ := realize {h}
    have fh := Finset.mem_singleton_self h
    exact fun a ↦ n ((r.sides fh).2 ((e _ fh).trans a))
  have ww : Set.Infinite {x | P.W x ∧ Q.W x} := by
    intro finite
    have fin : Set.Finite {x | P.W x ∧ ¬ Q.forward.L x} := by
      apply (wh.finite.union finite).subset
      exact fun x t ↦ ((Q.forward.cover x).resolve_left t.2).imp
        (fun h ↦ ⟨t.1,h⟩) (fun w ↦ ⟨t.1,w⟩)
    apply P.noLowerWall Q fin _ miss
    apply ((Q.forward.cover h).resolve_left ?_).resolve_left nh
    intro lh
    obtain ⟨d,rd,no⟩ := Q.forward.low _ lh
    exact many _ rd (fin.subset fun _ a ↦ ⟨a.1,fun l ↦ no _ l a.2⟩)
  have returns (F : Finset X) : ∃ l z w, Return M F l z w ∧
      P.forward.L l ∧ P.W z ∧ P.forward.L w ∧ ∀ t ∈ F, M.L t w = Q.f t := by
    obtain ⟨x,wx,qx⟩ := ww.nonempty
    obtain ⟨y,⟨wy,qy⟩,ne⟩ := ww.exists_notMem_finset {x}
    have fin := fewW x y wx wy (fun eq ↦ ne (by simp [eq]))
    obtain ⟨l,z,w,r,ll,wz,_,e⟩ := realize (insert x (insert y (F ∪ fin.toFinset)))
    have s : F ⊆ insert x (insert y (F ∪ fin.toFinset)) := fun t ft ↦ by simp [ft]
    have ret : Return M F l z w :=
      ⟨r.edge,r.up,r.down,fun t ft ↦ r.low t (s ft),fun t ft ↦ r.high t (s ft)⟩
    refine ⟨l,z,w,ret,ll,wz,?_,fun t ft ↦ e _ (s ft)⟩
    apply (P.forward.cover w).resolve_right
    intro t
    have inW := t.resolve_left (fun hw ↦ P.forward.cut _ _ hw ll r.down)
    have xw : Red (M.L x w) := by rw [e x (by simp)]; exact Q.fw _ qx
    have yw : Red (M.L y w) := by rw [e y (by simp)]; exact Q.fw _ qy
    have fw := fin.mem_toFinset.mpr ⟨inW,xw,yw⟩
    have bad := r.high w (by simp [fw])
    rw [flip M (.inl rfl) r.up] at bad
    unfold Red at bad
    omega
  have cut (x) (hx : P.forward.H x) (lx : Q.forward.L x) : False := by
    obtain ⟨_,_,w,_,_,_,lw,e⟩ := returns {x}
    exact P.forward.cut _ _ hx lw ((e _ (Finset.mem_singleton_self x)).trans lx)
  refine ⟨ThinPairs.oneMeet fewL ?_,ThinPairs.oneMeet fewL ?_,wh,cut,ww,
    ⟨h,hh,((Q.forward.cover _).resolve_left (cut h hh)).resolve_left nh,miss⟩,returns⟩
  · intro F
    obtain ⟨l,_,_,r,ll,_,_,e⟩ := returns F
    refine ⟨l,?_,ll,fun t ft a ↦ (r.sides ft).1 ((e _ ft).trans a)⟩
    intro fl
    have := r.low _ fl
    rw [M.L_self] at this
    unfold Red at this
    omega
  · intro F
    obtain ⟨_,_,w,r,_,_,lw,e⟩ := returns F
    refine ⟨w,?_,lw,fun t ft a ↦ by rw [e t ft]; exact Q.fw _ a⟩
    intro fw
    have bad := r.high _ fw
    rw [flip M (.inl rfl) r.up] at bad
    unfold Red at bad
    omega

/-- A universal tail at a wall point yields a second frame with almost
the entire old lower class contained in its upper class. -/
theorem lowerOverlapOfTail (fewW : ThinPairs M P.W) (fewL : ThinPairs M P.forward.L)
    {p a : X} (wp : P.W p) (pa : Red (M.L p a))
    (tail : ∀ x, M.L p x = M.L p a → M.L a x = 3 → P.Universal x) :
    ∃ Q : Frame M, P.LowerOverlap Q := by
  classical
  have : Nonempty X := ⟨p⟩
  have ne : p ≠ a := by rintro rfl; rw [M.L_self] at pa; unfold Red at pa; omega
  obtain ⟨u,pu,au⟩ := bracket M pa (.inl rfl) ne
  have up := reverseRed M (pu.symm ▸ pa : Red (M.L p u))
  have np : p ≠ u := by rintro rfl; rw [M.L_self] at up; unfold Red at up; omega
  obtain ⟨v,pv,uv⟩ := bracket M pa (.inl rfl) np
  have av := step M (.inl rfl) au uv (comparable M pa rfl pv)
  have diff : u ≠ v := by rintro rfl; rw [M.L_self] at uv; omega
  obtain ⟨h,hh,uh,miss,many⟩ := P.distinguish (tail _ pu au) (tail _ pv av) diff
    (comparable M pa pu pv) up
  have pick (F : Finset X) : ∃ l z w, Return M F l z w ∧ P.forward.L l ∧
      P.W z ∧ ¬ Red (M.L h z) := by
    obtain ⟨z,wz,uz,hi⟩ := P.highAtTail fewW wp pa tail pu au pv av diff F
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
  refine ⟨Q,P.transfer Q fewW fewL hh miss many ?_⟩
  intro F
  obtain ⟨D,s,e⟩ := hit F
  exact ⟨_,_,_,⟨(ret D).edge,(ret D).up,(ret D).down,
    fun _ f ↦ (ret D).low _ (s f),fun _ f ↦ (ret D).high _ (s f)⟩,ll D,wz D,blue D,e⟩

theorem lowerOverlapOfFailure (fewW : ThinPairs M P.W) (fewL : ThinPairs M P.forward.L)
    (fail : ¬ P.HighAvailable) : ∃ Q : Frame M, P.LowerOverlap Q := by
  obtain ⟨_,_,wp,pa,tail⟩ := P.universalTail fail
  exact P.lowerOverlapOfTail fewW fewL wp pa tail

namespace LowerOverlap

variable {P Q} (r : P.LowerOverlap Q)

include r

theorem lh : Set.Finite {x | P.forward.L x ∧ ¬ Q.forward.H x} := by
  apply (r.ll.finite.union r.lw.finite).subset
  rintro x ⟨l,nh⟩
  rcases Q.forward.cover x with u|u|u
  · exact .inl ⟨l,u⟩
  · exact (nh u).elim
  · exact .inr ⟨l,u⟩

theorem ql : Set.Subsingleton {x | Q.forward.L x ∧ ¬ P.W x} := by
  apply r.ll.anti
  rintro x ⟨l,nw⟩
  exact ⟨(P.forward.cover x).resolve_right
    (fun t ↦ r.cut x (t.resolve_right nw) l),l⟩

/-- At most one point belongs to both upper classes. Any two would
share the entire universal tail, up to finite exceptions, in the new
upper class. -/
theorem hh (fewH : ThinPairs M Q.forward.H) (fail : ¬ P.HighAvailable) :
    Set.Subsingleton {x | P.forward.H x ∧ Q.forward.H x} := by
  classical
  rintro x ⟨px,qx⟩ y ⟨py,qy⟩
  by_contra ne
  have fin := fewH x y qx qy ne
  obtain ⟨p,a,_,pa,tail⟩ := P.universalTail fail
  obtain ⟨u,pu,hi⟩ := extreme M pa (.inl rfl) p
    (insert a (r.lh.toFinset ∪ fin.toFinset))
  have hu := tail u pu ((hi a (by simp)).resolve_left (comparable M pa rfl pu))
  have qu : Q.forward.H u := by
    by_contra n
    have f := r.lh.mem_toFinset.mpr ⟨hu.1,n⟩
    have := hi u (by simp [f])
    rw [M.L_self] at this
    unfold Red at this
    omega
  have f := fin.mem_toFinset.mpr ⟨qu,reverseRed M (hu.2 x px),reverseRed M (hu.2 y py)⟩
  have := hi u (by simp [f])
  rw [M.L_self] at this
  unfold Red at this
  omega

theorem hl (fewH : ThinPairs M Q.forward.H) (fail : ¬ P.HighAvailable) :
    Set.Finite {x | Q.forward.H x ∧ ¬ P.forward.L x} := by
  apply ((r.hh fewH fail).finite.union r.wh.finite).subset
  rintro x ⟨h,nl⟩
  exact ((P.forward.cover x).resolve_left nl).imp (fun a ↦ ⟨a,h⟩) (fun b ↦ ⟨b,h⟩)

theorem hw (fewH : ThinPairs M Q.forward.H) (fail : ¬ P.HighAvailable) :
    Set.Subsingleton {x | P.forward.H x ∧ ¬ Q.W x} := by
  apply (r.hh fewH fail).anti
  rintro x ⟨h,nw⟩
  exact ⟨h,((Q.forward.cover x).resolve_left (r.cut x h)).resolve_right nw⟩

/-- A common wall point sees all sufficiently high points of the old
upper class in red. -/
theorem highPoint (fewW : ThinPairs M P.W) (fail : ¬ P.HighAvailable) :
    ∃ z, P.W z ∧ Q.W z ∧ ∃ F : Finset X, ∀ h, P.forward.H h →
      (∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3) → Red (M.L z h) := by
  classical
  obtain ⟨p,a,wp,pa,tail⟩ := P.universalTail fail
  have ne : p ≠ a := by rintro rfl; rw [M.L_self] at pa; unfold Red at pa; omega
  obtain ⟨u,pu,au⟩ := bracket M pa (.inl rfl) ne
  obtain ⟨d,rd,miss⟩ := P.forward.low _ (tail _ pu au).1
  obtain ⟨v,pv,hi⟩ := extreme M pa (.inl rfl) p
    (insert a (insert u (r.lh.toFinset ∪ r.wh.finite.toFinset)))
  have av := (hi a (by simp)).resolve_left (comparable M pa rfl pv)
  have hv := tail v pv av
  have qv : Q.forward.H v := by
    by_contra n
    have f := r.lh.mem_toFinset.mpr ⟨hv.1,n⟩
    have := hi v (by simp [f])
    rw [M.L_self] at this
    unfold Red at this
    omega
  have uv : u ≠ v := by
    rintro rfl
    have := hi u (by simp)
    rw [M.L_self] at this
    unfold Red at this
    omega
  obtain ⟨z,uz,vz⟩ := bracket M rd (.inl rfl) uv
  have wz := ((P.forward.cover z).resolve_left (fun l ↦ miss _ l uz)).resolve_left (by
    intro hz
    have := hv.2 z hz
    unfold Red at this
    omega)
  refine ⟨z,wz,?_,P.highMeets fewW wp pa tail pv av wz vz⟩
  apply ((Q.forward.cover z).resolve_left (fun l ↦ Q.forward.cut _ _ qv l vz)).resolve_left
  intro hz
  have f := r.wh.finite.mem_toFinset.mpr ⟨wz,hz⟩
  have := hi z (by simp [f])
  have := flip M (.inl rfl) vz
  unfold Red at *
  omega

/-- All the common wall points use one and the same sign in the old
wall, and the other sign in the new wall. -/
theorem uniform (fewW : ThinPairs M P.W) (fewH : ThinPairs M Q.forward.H)
    (fail : ¬ P.HighAvailable) :
    ∃ d, Red d ∧ ∀ x, P.W x → Q.W x →
      (∀ y, P.W y → Red (M.L x y) → M.L x y = d) ∧
      (∀ y, Q.W y → Red (M.L x y) → M.L x y ≠ d) := by
  classical
  obtain ⟨z,wz,qz,F,see⟩ := r.highPoint fewW fail
  obtain ⟨d,e,rd,re,ne,_,_,_,zu⟩ := P.wallSignsOfSmall Q r.ll.finite wz qz
  have fin := (r.hw fewH fail).finite
  refine ⟨d,rd,fun x wx qx ↦ ?_⟩
  obtain ⟨b,c,rb,rc,bc,_,_,xp,xq⟩ := P.wallSignsOfSmall Q r.ll.finite wx qx
  obtain ⟨E,rule⟩ := P.forward.control (x := x) rc (fun y wy xy ↦
    bc ((xp _ wy (xy.symm ▸ rc)).symm.trans xy))
  obtain ⟨h,xh,hi⟩ := extreme M rc (.inl rfl) x (E ∪ F ∪ fin.toFinset)
  have hh := ((rule _ xh).2 (fun t f ↦ hi _ (by simp [f]))).1
  have qh : Q.W h := by
    by_contra n
    have f := fin.mem_toFinset.mpr ⟨hh,n⟩
    have := hi h (by simp [f])
    rw [M.L_self] at this
    unfold Red at this
    omega
  have zh := see h hh fun t f ↦ hi _ (by simp [f])
  have hx := reverseRed M (xh.symm ▸ rc : Red (M.L x h))
  have hz := reverseRed M zh
  have eq : M.L h x = M.L h z := by
    obtain ⟨a,ra,no⟩ := Q.wall h qh
    have := no x qx
    have := no z qz
    unfold Red at *
    omega
  have ce : c = e := by
    rw [← xh,M.L_conv sound.lawful h x,eq,← M.L_conv sound.lawful h z]
    exact zu _ qh zh
  have bd : b = d := by unfold Red at *; omega
  exact ⟨fun y wy xy ↦ (xp _ wy xy).trans bd,
    fun y wy xy eq ↦ ne (eq.symm.trans ((xq _ wy xy).trans ce))⟩

end LowerOverlap
end Frame
end RACatalog.S0N2.RA79
