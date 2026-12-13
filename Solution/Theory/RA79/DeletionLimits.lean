/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Deletion

/-!
# Taking two simultaneous columns

Fix a point of the complement and a prescribed red sign. Choose an extreme
point h with that sign, and return by two blue steps through w to a point in
an early piece. Both h and w belong to the deleted block. The limit records
their roles and the labels from each old point to h and w. A finite test
can always be realized by a single pair with the chosen roles.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion.Sum
open Filter
variable {X I : Type*} [LinearOrder I] {M : code.Rep X} {a b d : ℕ} {x y z : X} {S : Sum M I}

theorem noPath (xy : M.L x y = 1) (yz : M.L y z = 1) {t}
    (p : Red (M.L x t)) (q : Red (M.L y t)) (r : Red (M.L z t)) : False := by
  have m := (cyc (.inl rfl) xy p q).2
  have n := (cyc (.inl rfl) yz q r).1
  omega

variable (S) in
theorem lower (k : Blue b) (F : Finset X) (a : X) :
    ∃ l, ¬ S.A l ∧ ∀ t ∈ F, Before b (S.i l) (S.i t) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨l,_,_,o,_⟩ := S.far (S.i a) k
    exact ⟨l,o,by simp⟩
  | @insert t F _ ih =>
    obtain ⟨l,o,p⟩ := ih
    by_cases h : Before b (S.i l) (S.i t)
    · exact ⟨l,o,by simpa using And.intro h p⟩
    obtain ⟨r,_,_,v,_,_,q,_⟩ := S.far (S.i t) (br k)
    have m := q.back
    rw [bd k] at m
    have c : Before b (S.i r) (S.i l) := by unfold Before Blue at *; grind
    refine ⟨r,v,?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨m,fun u hu ↦ c.trans (p u hu)⟩

theorem finitePair (o : ¬ S.A x) (k : Blue b) (r : Red a) (F : Finset X) :
    ∃ h w, S.A h ∧ S.A w ∧ M.L x h = a ∧ M.L h w = b ∧
      ∀ t ∈ F, (Red (M.L t h) ∨ M.L t h = b) ∧
        (¬ S.A t → Red (M.L t w) ∨ M.L t w = 7-b) := by
  classical
  obtain ⟨u,v,z,ou,ov,oz,iu,iv,iz,e,f⟩ := S.ray (S.i x) k
  obtain ⟨h,xh,hi⟩ := extreme M r k x (insert u (insert v (insert z F)))
  simp only [Finset.forall_mem_insert] at hi
  have ah : S.A h := by
    by_contra n
    have y := S.ordered n ou (by rw [← S.same o n (xh.symm ▸ r)]; exact iu)
    have m := flip M k y
    have t := hi.1
    unfold Red Blue at *
    omega
  obtain ⟨t,ot,it,th⟩ : ∃ t, ¬ S.A t ∧ Before b (S.i x) (S.i t) ∧ M.L t h = b := by
    rcases hi.1 with p|p
    · rcases hi.2.1 with q|q
      · rcases hi.2.2.1 with s|s
        · exact (noPath e f p q s).elim
        · exact ⟨z,oz,iz,s⟩
      · exact ⟨v,ov,iv,q⟩
    · exact ⟨u,ou,iu,p⟩
  obtain ⟨l,ol,il⟩ := S.lower k (insert x F) x
  rw [Finset.forall_mem_insert] at il
  obtain ⟨p,op,ip,hp⟩ := S.edge ah ol
  obtain ⟨w,hw,wp⟩ := middle M k hp
  have aw : S.A w := by
    by_contra n
    have rel : Before b (S.i p) (S.i t) := ip.symm ▸ il.1.trans it
    have m := (S.shift op n (flip M k wp) (br k) rel.back).back
    rw [bd k] at m
    exact tri k th hw (S.ordered n ot m)
  refine ⟨h,w,ah,aw,xh,hw,fun c hc ↦ ⟨hi.2.2.2 c hc,fun out ↦ ?_⟩⟩
  apply or_iff_not_imp_left.mpr
  intro nr
  exact flip M k (step M k wp (S.ordered op out (by rw [ip]; exact il.2 c hc))
    fun q ↦ nr (reverseRed M q))

structure Pair (S : Sum M I) (b : ℕ) where
  blue : Blue b
  d : ℕ
  e : ℕ
  f : X → ℕ
  g : X → ℕ
  high : ∀ x, Red (f x) ∨ f x = b
  low : ∀ x, ¬ S.A x → Red (g x) ∨ g x = 7-b
  test : ∀ F : Finset X, ∃ h w, S.Has h d ∧ S.Has w e ∧ M.L h w = b ∧
    ∀ t ∈ F, M.L t h = f t ∧ M.L t w = g t

theorem profiles (o : ¬ S.A x) (k : Blue b) (r : Red a) :
    ∃ P : S.Pair b, P.f x = a := by
  classical
  choose h w ah aw xh hw ev using finitePair o k r
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have mem (t : X) : ∀ᶠ D in f, t ∈ D :=
    ((eventually_ge_atTop ({t} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ sub ↦ sub (Finset.mem_singleton_self t)
  have pick (g : Finset X → ℕ) (lt : ∀ F, g F < 5) :
      ∃ d, ∀ᶠ F in f, g F = d := by
    let l (F : Finset X) : Fin 5 := ⟨_,lt F⟩
    obtain ⟨i,hi⟩ : ∃ i : Fin 5, ∀ᶠ F in f, l F = i :=
      Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun F ↦ ⟨l F,rfl⟩)
    exact ⟨i.val,hi.mono fun _ u ↦ congrArg Fin.val u⟩
  have small (t) : S.role t < 5 := by have := S.roleRed t; unfold Red at this; omega
  obtain ⟨d,ed⟩ := pick (fun F ↦ S.role (h F)) (fun F ↦ small _)
  obtain ⟨e,ee⟩ := pick (fun F ↦ S.role (w F)) (fun F ↦ small _)
  choose u eu using fun t ↦ pick (fun F ↦ M.L t (h F)) (fun _ ↦ M.lt _ _)
  choose v ev' using fun t ↦ pick (fun F ↦ M.L t (w F)) (fun _ ↦ M.lt _ _)
  refine ⟨⟨k,d,e,u,v,?_,?_,?_⟩,?_⟩
  · intro t
    obtain ⟨F,m,p⟩ := ((mem t).and (eu t)).exists
    rw [← p]
    exact (ev F t m).1
  · intro t out
    obtain ⟨F,m,p⟩ := ((mem t).and (ev' t)).exists
    rw [← p]
    exact (ev F t m).2 out
  · intro F
    have all : ∀ᶠ D in f, ∀ t ∈ F, M.L t (h D) = u t ∧ M.L t (w D) = v t :=
      (eventually_all_finset F).mpr fun t _ ↦ (eu t).and (ev' t)
    obtain ⟨D,a₁,a₂,m⟩ := (ed.and (ee.and all)).exists
    exact ⟨h D,w D,⟨ah D,a₁⟩,⟨aw D,a₂⟩,hw D,m⟩
  · obtain ⟨D,e₁⟩ := (eu x).exists
    exact e₁.symm.trans (xh D)

end RACatalog.S0N2.RA79.Deletion.Sum
