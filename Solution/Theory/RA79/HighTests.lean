/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CompleteEnd
public import Solution.Theory.RA79.MiddleTwo

/-!
# Every high region supplies tests for the same end

For each ordinary p, three points in an arbitrary high region suffice
to test whether a new point is red to or above p. In particular, if
no triangle occurs in a high region, sufficiently high red pairs have
all their common blue successors in the region. This rules out a
bipartite high region.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open Deletion PageCover
variable {X : Type*} {M : code.Rep X} {b : ℕ} {x y : X}

private theorem abovePoint (M : code.Rep X) (k : Blue b) (p : X) (F : Finset X) :
    ∃ x, Extreme M F b x ∧ M.L p x = b := by
  classical
  obtain ⟨s,ps,_⟩ := extreme M (.inl rfl) k p ∅
  obtain ⟨x,sx,hx⟩ := extreme M (.inr rfl) k s (insert p F)
  exact ⟨x,fun z m ↦ hx z (Finset.mem_insert_of_mem m),
    (hx p (by simp)).resolve_left (comparable M (.inr rfl) (rev (.inl rfl) ps) sx)⟩

open Classical in
/-- Replace a single test by a fork with three vertices in the desired region. -/
theorem highTest (M : code.Rep X) (k : Blue b) (p : X) (F : Finset X) :
    ∃ x y z, Extreme M F b x ∧ Extreme M F b y ∧ Extreme M F b z ∧
      M.L x y = 1 ∧ M.L x z = 2 ∧
      ∀ t, Extreme M {x,y,z} b t → Red (M.L p t) ∨ M.L p t = b := by
  obtain ⟨x,f,px⟩ := abovePoint M k p F
  have ne : x ≠ p := by rintro rfl; rw [M.L_self] at px; unfold Blue at k; omega
  have side {a} (r : Red a) : ∃ y, Extreme M F b y ∧ M.L x y = a ∧
      ∀ t, M.L t p = b → M.L x t = a → M.L t y = b := by
    obtain ⟨u,xu,pu⟩ := bracket M r k ne
    obtain ⟨y,xy,h⟩ := extreme M r k x (insert u F)
    have uy := (h u (by simp)).resolve_left (comparable M r xu xy)
    refine ⟨y,fun z m ↦ h z (by simp [m]),xy,fun t tp xt ↦ ?_⟩
    exact step M k (step M k tp pu (comparable M r xt xu)) uy (comparable M r xt xy)
  obtain ⟨y,g,xy,u⟩ := side (.inl rfl)
  obtain ⟨z,h,xz,v⟩ := side (.inr rfl)
  refine ⟨x,y,z,f,g,h,xy,xz,fun t test ↦ ?_⟩
  have first := test x (by simp)
  have wrong {a' : X} (e : M.L t a' = b)
      (m : a' ∈ ({x,y,z} : Finset X)) : False := by
    have q := test a' m
    rw [flip M k e] at q
    unfold Red at q
    unfold Blue at k
    omega
  by_contra! no
  have nz : M.L p t ≠ 0 := by
    intro e
    rw [← (M.eq_zero_iff _ _).mp e,flip M k px] at first
    unfold Red at first
    unfold Blue at k
    omega
  have lt : M.L p t < 5 := M.lt _ _
  have pt : M.L p t = 7 - b := by unfold Red at no; unfold Blue at k; omega
  have tp := (flip M (br k) pt).trans (bd k)
  rcases first with (a|a)|a
  · exact wrong (u t tp a) (by simp)
  · exact wrong (v t tp a) (by simp)
  exact tri k px a tp


/-- Any region defined by one finite test has enough points to
replace an arbitrary other finite test. -/
theorem internalTests (M : code.Rep X) (k : Blue b) (F E : Finset X) :
    ∃ G : Finset X, (∀ x ∈ G, Extreme M F b x) ∧
      ∀ t, Extreme M G b t → Extreme M E b t := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨∅,by simp,fun _ _ _ m ↦ by simp at m⟩
  | @insert p E _ ih =>
    obtain ⟨G,h,g⟩ := ih
    obtain ⟨x,y,z,fx,fy,fz,_,_,s⟩ := highTest M k p F
    refine ⟨G ∪ {x,y,z},?_,?_⟩
    · simp only [Finset.forall_mem_union,Finset.forall_mem_insert]
      exact ⟨h,fx,fy,by simpa using fz⟩
    intro t test q m
    rcases Finset.mem_insert.mp m with rfl|a
    · exact s t (fun u v ↦ test u (Finset.mem_union_right G v))
    exact g t (fun u v ↦ test u (Finset.mem_union_left _ v)) q a

/-- Either a common successor is in the region, or a point in the
finite test completes the edge to a red triangle. -/
theorem successorTest (M : code.Rep X) (k : Blue b) (E : Finset X) :
    ∃ F : Finset X, ∀ x y, Extreme M F b x → Extreme M F b y →
      (∃ p, Extreme M E b p ∧ Red (M.L x p) ∧ Red (M.L y p)) ∨
      ∀ t, M.L x t = b → M.L y t = b → Extreme M E b t := by
  obtain ⟨G,h,g⟩ := internalTests M k E E
  refine ⟨G,fun x y hx hy ↦ or_iff_not_imp_left.mpr fun no t xt yt ↦ g t ?_⟩
  by_contra bad
  obtain ⟨p,m,f⟩ := failedTest k bad
  exact no ⟨p,h p m,f x hx xt,f y hy yt⟩

/-- At each end the red graph requires at least three colours on
every high region. -/
theorem notBipartite [Nonempty X] (k : Blue b) (c : X → Bool) :
    ¬ BipartiteEnd.Proper M b c := by
  classical
  intro t
  obtain ⟨E,col⟩ := BipartiteEnd.completeRegion k t
  obtain ⟨G,test⟩ := successorTest M k E
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨x,_,fx⟩ := extreme M (.inl rfl) k p (E ∪ G)
  obtain ⟨y,xy,fy⟩ := extreme M (.inl rfl) k x (E ∪ G)
  have ex : Extreme M E b x := fun u m ↦ fx u (Finset.mem_union_left G m)
  have ey : Extreme M E b y := fun u m ↦ fy u (Finset.mem_union_left G m)
  have ne := (col x y ex ey).mp (.inl xy)
  have colours (z) (ez : Extreme M E b z) : Red (M.L x z) ↔ ¬ Red (M.L y z) := by
    rw [col x z ex ez,col y z ey ez]
    revert ne
    cases c x <;> cases c y <;> cases c z <;> decide
  rcases test x y (fun u m ↦ fx u (Finset.mem_union_right E m))
      (fun u m ↦ fy u (Finset.mem_union_right E m)) with ⟨z,h,a,d⟩|all
  · exact (colours z h).mp a d
  have bl : b < code.k := by rcases k with rfl|rfl <;> decide
  obtain ⟨z,xz,zy⟩ := M.wit x y b (code.conv b) bl (sound.lawful.conv_lt bl)
    (by rw [xy]; rcases k with rfl|rfl <;> decide)
  have yz : M.L y z = b := by rw [M.L_conv sound.lawful z y,zy,sound.lawful.conv_conv bl]
  exact rb ((colours z (all z xz yz)).mpr (fun r ↦ rb r k yz)) k xz

end RACatalog.S0N2.RA79.EndColumn
