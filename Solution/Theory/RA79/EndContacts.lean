/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HalfContacts
public import Solution.Theory.RA79.EndSwitch
public import Solution.Theory.RA79.RootExtension

/-! # Finite contact tests between an end and an arbitrary limit

If all half-graphs are aligned, there is still a symmetric contact
relation between end samples and ordinary samples. Which samples
are required to be extreme matters here.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.PageCover
open Deletion EndSwitch
variable {X : Type*} {M : code.Rep X} {A B : X → Prop} {b : ℕ}

def EndFrom (M : code.Rep X) (A D : X → Prop) (b : ℕ) :=
  Samples M A D (fun F z ↦ ∀ x ∈ F, Red (M.L x z) ∨ M.L x z = b)

theorem EndFrom.fromSupport (e : EndFrom M A B b) : From M A B := by
  intro F
  obtain ⟨x,o,h,s,_⟩ := e F
  exact ⟨x,o,h,s⟩

/-- If the first chain was sampled at an end, its comparison with
each earlier point on the other chain is opposite to its own direction. -/
theorem EndFrom.forceOfAlignment (all : AllAligned M) (h : EndFrom M A B b) : Forces M B A := by
  by_contra bad
  unfold Forces at bad
  push Not at bad
  have n : From M B (fun x ↦ ¬ A x) := by
    intro F
    obtain ⟨x,o,s,q⟩ := bad F
    exact ⟨x,o,q,s⟩
  obtain ⟨x,y,a,k,c,d,F,G,t,r,p⟩ := Samples.asymmetric h n.samples
  obtain ⟨rfl,rfl⟩ := all t
  have hi := (r 1).1
  obtain ⟨u,v⟩ := (p 0 1 (by decide)).1
  have e := hi _ u
  have f := hi _ v
  rw [(t.chains 0 1 (by decide)).1] at e
  rw [flip M t.blue (t.late 1 0 (by decide))] at f
  have := t.blue
  unfold Red at *
  omega

/-- Complete a row by choosing two paths and one further midpoint.
Only the indicated input labels are needed. -/
private theorem completeRow (M : code.Rep X) (k : Blue b) (x y u v : X) :
    ∃ l m z, Red (M.L u v) → M.L x y = b →
      M.L x l = M.L u v ∧ M.L l y = M.L u v ∧ M.L y z = b ∧ M.L z l = b ∧
      M.L v m = b ∧ M.L m u = b := by
  by_cases r : Red (M.L u v)
  · by_cases e : M.L x y = b
    · have ne : x ≠ y := fun h ↦ by rw [h,M.L_self] at e; omega
      obtain ⟨l,xl,ly⟩ := redPath M r ne (by unfold Red at r; omega)
      obtain ⟨m,vm,mu⟩ := middle M k (reverseRed M r)
      obtain ⟨z,yz,zl⟩ := middle M k (reverseRed M (ly.symm ▸ r))
      exact ⟨l,m,z,fun _ _ ↦ ⟨xl,ly,yz,zl,vm,mu⟩⟩
    exact ⟨x,x,x,fun _ h ↦ (e h).elim⟩
  exact ⟨x,x,x,fun h ↦ (r h).elim⟩

private theorem remember (k : Blue b) (e : EndFrom M B A b) (w : X → X → X → X → Fin 7 → X) :
    Samples M B A (fun F y ↦ (∀ x ∈ F, Red (M.L x y) ∨ M.L x y = b) ∧
      ∀ x ∈ F, ∀ t ∈ F, ∀ u ∈ F, ∀ v ∈ F, ∀ i, M.L (w x t u v i) y ≠ 7-b) := by
  classical
  intro F
  let H := F.biUnion fun x ↦ F.biUnion fun t ↦ F.biUnion fun u ↦ F.biUnion fun v ↦
    Finset.univ.image (w x t u v)
  obtain ⟨y,o,a,f,h⟩ := e (F ∪ H)
  refine ⟨y,fun m ↦ o (Finset.mem_union_left _ m),a,fun z m ↦ f z (Finset.mem_union_left _ m),
    fun z m ↦ h z (Finset.mem_union_left _ m),fun x i t j u l v n r ↦ ?_⟩
  have mem : w x t u v r ∈ H := Finset.mem_biUnion.mpr ⟨x,i,Finset.mem_biUnion.mpr
    ⟨t,j,Finset.mem_biUnion.mpr ⟨u,l,Finset.mem_biUnion.mpr
      ⟨v,n,Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩⟩⟩⟩
  have q := h _ (Finset.mem_union_right _ mem)
  unfold Red at q
  omega

private theorem conflict (all : AllAligned M) (k : Blue b)
    (a : From M A B) (e : EndFrom M B (fun z ↦ ¬ A z) b) : False := by
  classical
  choose l m z ok using completeRow M k
  let w (x y u v : X) : Fin 7 → X := fun s ↦
    match s.val with
    | 0 => x
    | 1 => y
    | 2 => l x y u v
    | 3 => u
    | 4 => m x y u v
    | 5 => v
    | _ => z x y u v
  obtain ⟨x,y,r,q,c,d,F,G,t,h,o⟩ := Samples.asymmetric a.samples (remember k e w)
  obtain ⟨rfl,rfl⟩ := all t
  have same : d = b := by
    have f := (h 1).2.1 _ (o 0 1 (by decide)).2.2
    rw [(t.chains 0 1 (by decide)).2] at f
    unfold Red at f
    have := t.blue
    omega
  subst d
  let p (i : ℕ) := w (x (3*i+2)) (y (3*i+1)) (x (3*i)) (y (3*i))
  have row (i : ℕ) : Row M r b (p i 0) (p i 1) (p i 2) (p i 3) (p i 4) (p i 5) (p i 6) := by
    have uv := t.early (3*i) (3*i) le_rfl
    have xy := t.late (3*i+2) (3*i+1) (by omega)
    have f := ok _ _ _ _ (uv.symm ▸ t.red) xy
    rw [uv] at f
    exact ⟨xy,f.1,f.2.1,f.2.2.1,f.2.2.2.1,uv,f.2.2.2.2.1,f.2.2.2.2.2,
      (t.chains _ _ (by omega)).1,(t.chains _ _ (by omega)).2,t.early _ _ (by omega),
      t.late _ _ (by omega)⟩
  let label (i j : ℕ) (s t : Fin 7) : Fin 5 := ⟨M.L (p i s) (p j t),M.lt _ _⟩
  obtain ⟨g,D,inc,hom⟩ := thin label
  let d s t := (D s t).val
  have eq (s t : Fin 7) (i j : ℕ) (lt : i < j) : M.L (p (g i) s) (p (g j) t) = d s t :=
    congrArg (fun f ↦ (f s t).val) (hom i j lt)
  have pair := fun s t ↦ eq s t 0 1 (by decide)
  have lt := inc (show 0 < 1 by decide)
  have high (s) (j : ℕ) (u : 3*g 0 + 2 < j) : M.L (p (g 0) s) (y j) ≠ 7-b :=
    (h j).2.2 _ (o _ _ u).2.1 _ (o _ _ (by omega)).2.2
      _ (o _ _ (by omega)).2.1 _ (o _ _ (by omega)).2.2 s
  apply impossible M (fun s i ↦ p (g i) s) d r b t.red k (fun i ↦ row _) eq
  · unfold Cross
    simp only [← pair]
    exact ⟨(t.chains _ _ (by omega)).1,(t.chains _ _ (by omega)).2,
      t.early _ _ (by omega),flip M k (t.late _ _ (by omega)),
      (t.chains _ _ (by omega)).1,(t.chains _ _ (by omega)).2,
      (t.chains _ _ (by omega)).1,(t.chains _ _ (by omega)).1,
      (t.chains _ _ (by omega)).2,(t.chains _ _ (by omega)).2,
      t.early _ _ (by omega),t.early _ _ (by omega),
      flip M k (t.late _ _ (by omega)),flip M k (t.late _ _ (by omega)),
      t.early _ _ (by omega),flip M k (t.late _ _ (by omega))⟩
  · intro s
    rw [← pair,← pair]
    exact ⟨high s _ (by omega),high s _ (by omega)⟩
  exact all.matrix _ _ eq

/-- An end sample of B may be required to pass this finite test. -/
def EndForces (M : code.Rep X) (B D : X → Prop) (b : ℕ) :=
  ∃ F : Finset X, ∀ z ∉ F, (∀ x ∈ F,
    (B x ↔ Red (M.L x z)) ∧ (Red (M.L x z) ∨ M.L x z = b)) → D z

theorem EndForces.sample (t : EndForces M B A b) (h : EndLimit M B b) :
    EndFrom M B A b := by
  classical
  obtain ⟨F,f⟩ := t
  intro G
  obtain ⟨z,o,p⟩ := h (F ∪ G)
  exact ⟨z,fun m ↦ o (Finset.mem_union_right _ m),f z (fun m ↦ o (Finset.mem_union_left _ m))
    (fun x m ↦ p x (Finset.mem_union_left _ m)),
    fun x m ↦ (p x (Finset.mem_union_right _ m)).1,fun x m ↦ (p x (Finset.mem_union_right _ m)).2⟩

theorem From.forceEndOfAlignment (a : From M A B) (all : AllAligned M) (k : Blue b) :
    EndForces M B A b := by
  by_contra bad
  unfold EndForces at bad
  push Not at bad
  apply conflict all k a
  intro F
  obtain ⟨x,o,p,n⟩ := bad F
  exact ⟨x,o,n,fun t m ↦ (p t m).1,fun t m ↦ (p t m).2⟩

/-- Extreme samples and ordinary samples agree on red contact in both
directions. This concerns only pairs for which one sample is extreme. -/
structure EndAgreement (M : code.Rep X) : Prop where
  ordinary : ∀ {A B b}, EndFrom M A B b → Forces M B A
  extreme : ∀ {A B b}, From M A B → Blue b → EndForces M B A b

theorem agreementOfAlignment (h : AllAligned M) : EndAgreement M :=
  ⟨fun e ↦ e.forceOfAlignment h,fun a ↦ a.forceEndOfAlignment h⟩

theorem EndFrom.force (all : EndAgreement M) (h : EndFrom M A B b) : Forces M B A :=
  all.ordinary h

/-- Only the positive direction of contact at an end. The second
condition allows the converse to be deduced locally at a centre. -/
structure EndReflection (M : code.Rep X) : Prop where
  extreme : ∀ {A B b}, From M A B → Blue b → EndForces M B A b
  localRule : EndAgreement M ∨ ¬ RootInExtension M

theorem EndAgreement.reflect (h : EndAgreement M) : EndReflection M :=
  ⟨h.extreme,.inl h⟩

theorem From.forceEnd (a : From M A B) (all : EndReflection M) (k : Blue b) :
    EndForces M B A b := all.extreme a k

theorem EndLimit.reciprocity (e : EndLimit M B b) (all : EndAgreement M) (k : Blue b)
    (a : Limit M A) : From M A B ↔ EndFrom M B A b :=
  ⟨fun h ↦ (h.forceEnd all.reflect k).sample e,fun h ↦ (h.force all).fromLimit a⟩

theorem EndLimit.symmetry {c : ℕ} (e : EndLimit M B b) (all : EndReflection M)
    (k : Blue b) (a : EndLimit M A c) (l : Blue c) : From M A B ↔ From M B A :=
  ⟨fun h ↦ ((h.forceEnd all k).sample e).fromSupport,
    fun h ↦ ((h.forceEnd all l).sample a).fromSupport⟩

/-- An ordinary realization of A can be tested for contact with B. -/
theorem EndLimit.testOrdinary (e : EndLimit M B b) (all : EndAgreement M) (k : Blue b)
    (a : Limit M A) : Forces M A (fun x ↦ B x ↔ From M A B) := by
  by_cases h : From M A B
  · obtain ⟨F,f⟩ := ((e.reciprocity all k a).mp h).force all
    exact ⟨F,fun z o t ↦ iff_of_true (f z o t) h⟩
  have n := h
  unfold From at n
  push Not at n
  obtain ⟨F,f⟩ := n
  refine ⟨F,fun z o t ↦ iff_of_false (fun m ↦ ?_) h⟩
  obtain ⟨x,p,q⟩ := f z o m
  have := t x p
  tauto

/-- Conversely, an extreme realization of B can be tested for
contact with A. -/
theorem Limit.testExtreme (a : Limit M A) (all : EndAgreement M) (k : Blue b) (B : X → Prop) :
    EndForces M B (fun y ↦ A y ↔ From M A B) b := by
  by_cases h : From M A B
  · obtain ⟨F,f⟩ := h.forceEnd all.reflect k
    exact ⟨F,fun z o t ↦ iff_of_true (f z o t) h⟩
  have n : ¬ EndFrom M B A b := fun t ↦ h ((t.force all).fromLimit a)
  unfold EndFrom Samples at n
  push Not at n
  obtain ⟨F,f⟩ := n
  refine ⟨F,fun z o t ↦ iff_of_false (fun m ↦ ?_) h⟩
  obtain ⟨x,p,q,r⟩ := f z o m (fun x i ↦ (t x i).1)
  exact r ((t x p).2.resolve_left q)

end RACatalog.S0N2.RA79.PageCover
