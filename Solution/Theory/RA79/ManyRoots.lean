/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RootExtension

/-! # Arbitrarily many distinct roots for one half-graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter PageCover
universe u
variable {X : Type u} {M : code.Rep X} {P Q C : X → Prop}

def ManyRootExtension (M : code.Rep X) :=
  ∀ n : ℕ, ∃ (Y : Type u) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
    (∀ x y, R.L (e x) (e y) = M.L x y) ∧ FiniteCopies M R ∧
    ∃ (p : Fin n → Y) (x y : ℕ → Y) (a b : ℕ), Function.Injective p ∧
      HalfGraph R x y a b ∧ ∀ k i, Page R (x i) (y i) (p k)

theorem ManyRootExtension.single (h : ManyRootExtension M) : RootInExtension M := by
  obtain ⟨Y,R,e,j,u,v,p,x,y,a,b,_,o,t⟩ := h 1
  exact ⟨Y,R,e,j,u,v,p 0,x,y,a,b,o,t 0⟩

theorem chooseDistinct {A : X → Prop} (g : ∀ F : Finset X, ∃ t ∉ F, A t)
    (n : ℕ) : ∃ f : Fin n → X, Function.Injective f ∧ ∀ i, A (f i) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨f,h,v⟩ := ih
    obtain ⟨t,o,a⟩ := g (Finset.univ.image f)
    have ne (i : Fin n) : t ≠ f i := fun e ↦
      o (e.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    refine ⟨Fin.cons t f,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [ne,Ne.symm (ne _),h.eq_iff]
    intro i
    cases i using Fin.cases <;> simp [a,v]

namespace PageCover

theorem From.sharedRoots (a : From M P Q) (s : From M Q (fun x ↦ ¬ P x))
    {n : ℕ} {p : Fin n → X} (h : ∀ i, P (p i)) (g : ∀ i, Q (p i)) :
    ∃ (x y : ℕ → X) (c d : ℕ), HalfGraph M x y c d ∧
      ∀ k i, Page M (x i) (y i) (p k) := by
  classical
  have keep {D E : X → Prop} (f : From M D E) (v : ∀ i, D (p i)) :
      Samples M D E (fun _ z ↦ ∀ k, Red (M.L z (p k))) := by
    intro F
    obtain ⟨z,o,t,e⟩ := f (F ∪ Finset.univ.image p)
    exact ⟨z,fun m ↦ o (by simp [m]),t,fun x m ↦ e x (by simp [m]),
      fun k ↦ reverseRed M ((e _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).mp (v k))⟩
  obtain ⟨x,y,r,k,c,d,_,_,o,t,_⟩ := (keep a h).asymmetric (keep s g)
  exact ⟨x,y,r,k,⟨⟨c,o.first,fun i j h ↦ (o.chains i j h).1⟩,
    ⟨d,o.second,fun i j h ↦ (o.chains i j h).2⟩,o.red,o.blue,o.early,o.late⟩,
    fun u i ↦ ⟨(t i).1 u,(t i).2 u⟩⟩

def SharedOften (P Q : X → Prop) := ∀ F : Finset X, ∃ t ∉ F, P t ∧ Q t

theorem SharedOften.symm (h : SharedOften P Q) : SharedOften Q P := by
  intro F
  obtain ⟨t,o,a,b⟩ := h F
  exact ⟨t,o,b,a⟩

theorem From.manyShared (a : From M P Q) (s : From M Q (fun x ↦ ¬ P x))
    (h : SharedOften P Q) : ManyRootExtension M := by
  intro n
  obtain ⟨p,o,v⟩ := chooseDistinct (A := fun t ↦ P t ∧ Q t) h n
  obtain ⟨x,y,c,d,f,g⟩ := a.sharedRoots (p := p) s (fun i ↦ (v i).1) (fun i ↦ (v i).2)
  exact ⟨X,M,id,Function.injective_id,fun _ _ ↦ rfl,FiniteCopies.refl,p,x,y,c,d,o,f,g⟩

end PageCover

/-- Keep both chains inside C while realizing the asymmetric contact.
Fresh realizations of C give any prescribed finite number of roots. -/
theorem PageCover.manySuccessors {A B C : X → Prop}
    (a : From M A (fun z ↦ B z ∧ C z)) (b : From M B (fun z ↦ ¬ A z ∧ C z))
    (c : Limit M C) : ManyRootExtension M := by
  intro n
  classical
  have keep {D E : X → Prop} (h : From M D (fun z ↦ E z ∧ C z)) :
      Samples M D E (fun _ ↦ C) := by
    intro F
    obtain ⟨z,o,⟨t,s⟩,q⟩ := h F
    exact ⟨z,o,t,q,s⟩
  obtain ⟨x,y,r,k,d,l,_,_,h,m,_⟩ := (keep a).asymmetric (keep b)
  have many (F : Finset X) : ∃ f : Fin n → X, Function.Injective f ∧
      ∀ i, ∀ t ∈ F, C t ↔ Red (M.L t (f i)) := by
    apply chooseDistinct (A := fun z ↦ ∀ t ∈ F, C t ↔ Red (M.L t z))
    intro G
    obtain ⟨z,o,e⟩ := c (F ∪ G)
    exact ⟨z,fun v ↦ o (by simp [v]),fun t u ↦ e t (by simp [u])⟩
  choose z diff hit using many
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let R := Extension.rep M U
  let e : X → Germ (U : Filter (Finset X)) X := Germ.const
  let p (i : Fin n) : Germ (U : Filter (Finset X)) X := Germ.ofFun fun F ↦ z F i
  have mono : Function.Injective p := by
    intro i j eq
    have ev : ∀ᶠ F in U, z F i = z F j := Germ.coe_eq.mp eq
    obtain ⟨F,h⟩ := ev.exists
    exact diff F h
  have old (s t) : R.L (e s) (e t) = M.L s t := Extension.preserves M U s t
  have inj : Function.Injective e := fun s t eq ↦ (M.eq_zero_iff s t).mp
    ((old s t).symm.trans ((R.eq_zero_iff _ _).mpr eq))
  have red (i : Fin n) (t) (ct : C t) : Red (R.L (e t) (p i)) := by
    have mem : ∀ᶠ F in (U : Filter (Finset X)), t ∈ F :=
      ((eventually_ge_atTop ({t} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
        fun _ sub ↦ sub (Finset.mem_singleton_self t)
    obtain ⟨F,u,v⟩ := (mem.and (Extension.labels M U (fun _ ↦ t) (fun F ↦ z F i))).exists
    exact (congrArg Red v).mp ((hit F i t u).mp ct)
  refine ⟨_,R,e,inj,old,Extension.copies M U,p,e ∘ x,e ∘ y,r,k,mono,?_,
    fun u i ↦ ⟨red u _ (m i).1,red u _ (m i).2⟩⟩
  exact ⟨⟨d,h.first,fun i j lt ↦ (old _ _).trans (h.chains i j lt).1⟩,
    ⟨l,h.second,fun i j lt ↦ (old _ _).trans (h.chains i j lt).2⟩,
    h.red,h.blue,fun i j le ↦ (old _ _).trans (h.early i j le),
    fun i j lt ↦ (old _ _).trans (h.late i j lt)⟩

end RACatalog.S0N2.RA79
