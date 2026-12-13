/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedHalfGraph

/-! # Asymmetric contacts and the order of the two chains -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion
variable {X : Type*} {M : code.Rep X} {A B : X → Prop} {b : ℕ}

/-- Every ordered half-graph has both chains pointing in the direction
of the blue cross edges. -/
def AllAligned (M : code.Rep X) :=
  ∀ ⦃x y : ℕ → X⦄ ⦃a b c d⦄, OrderedHalfGraph M x y a b c d → c = b ∧ d = b

theorem AllAligned.matrix (h : AllAligned M) {ι : Type*} (p : ι → ℕ → X)
    (d : ι → ι → ℕ) (eq : ∀ s t i j, i < j → M.L (p s i) (p t j) = d s t)
    (s t : ι) (r : Red (d s t)) (k : Blue (d t s)) (u : Blue (d s s)) (v : Blue (d t t)) :
    d s s = 7-d t s ∧ d t t = 7-d t s :=
  h (show OrderedHalfGraph M (fun i ↦ p s (2*i)) (fun i ↦ p t (2*i+1))
    (d s t) (7-d t s) (d s s) (d t t) from
    ⟨r,br k,u,v,fun _ _ lt ↦ ⟨eq _ _ _ _ (by omega),eq _ _ _ _ (by omega)⟩,
      fun _ _ le ↦ eq _ _ _ _ (by omega),fun _ _ lt ↦ flip M k (eq _ _ _ _ (by omega))⟩)

namespace PageCover

/-- The extra conditions can use the full finite history, including
witnesses obtained by applying fixed functions to earlier points. -/
def Samples (M : code.Rep X) (A D : X → Prop) (P : Finset X → X → Prop) :=
  ∀ F : Finset X, ∃ z ∉ F, D z ∧ (∀ x ∈ F, A x ↔ Red (M.L x z)) ∧ P F z

theorem From.samples (a : From M A B) : Samples M A B (fun _ _ ↦ True) := by
  intro F
  obtain ⟨z,o,h,e⟩ := a F
  exact ⟨z,o,h,e,trivial⟩

private theorem blueOfConstant {x : ℕ → X} {d : Fin 5}
    (neq : x 0 ≠ x 1) (e : ∀ i j, i < j → M.L (x i) (x j) = d.val) : Blue d.val := by
  have nz := mt (M.eq_zero_iff _ _).mp neq
  rw [e 0 1 (by decide)] at nz
  have nr : ¬ Red d.val := fun r ↦ comparable M r (e 0 1 (by decide)) (e 0 2 (by decide))
    (by rw [e 1 2 (by decide)]; exact r)
  unfold Red at nr
  unfold Blue
  omega

/-- Realize A inside B and B outside A in alternation. The finite
histories survive Ramsey thinning. -/
theorem Samples.asymmetric {P Q : Finset X → X → Prop}
    (a : Samples M A B P) (s : Samples M B (fun z ↦ ¬ A z) Q) :
    ∃ (x y : ℕ → X) (r k c d : ℕ) (F G : ℕ → Finset X),
      OrderedHalfGraph M x y r k c d ∧
      (∀ i, P (F i) (x i) ∧ Q (G i) (y i)) ∧
      ∀ i j, i < j → (x i ∈ F j ∧ y i ∈ F j) ∧ x i ∈ G j ∧ y i ∈ G j := by
  classical
  let good (p : X × X × Finset X) :=
    B p.1 ∧ ¬ A p.2.1 ∧
      P p.2.2 p.1 ∧ Q (insert p.1 p.2.2) p.2.1
  let rel (p q : X × X × Finset X) :=
    p.1 ∈ q.2.2 ∧ p.2.1 ∈ q.2.2 ∧ p.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1 ∧
      Red (M.L p.1 q.2.1) ∧ Blue (M.L q.1 p.2.1)
  have more (E : Finset (X × X × Finset X)) (g : ∀ p ∈ E, good p) :
      ∃ q, good q ∧ ∀ p ∈ E, rel p q := by
    let F := E.biUnion fun p ↦ {p.1,p.2.1}
    obtain ⟨x,o,b,u,i⟩ := a F
    obtain ⟨y,t,n,v,j⟩ := s (insert x F)
    refine ⟨(x,y,F),⟨b,n,i,j⟩,fun p m ↦ ?_⟩
    have f : p.1 ∈ F := Finset.mem_biUnion.mpr ⟨p,m,by simp⟩
    have l : p.2.1 ∈ F := Finset.mem_biUnion.mpr ⟨p,m,by simp⟩
    have nz : M.L x p.2.1 ≠ 0 :=
      fun e ↦ o (((M.eq_zero_iff _ _).mp e).symm ▸ l)
    have nr : ¬ Red (M.L x p.2.1) :=
      fun e ↦ (g p m).2.1 ((u _ l).mpr (reverseRed M e))
    refine ⟨f,l,fun e ↦ o ((show p.1 = x from e) ▸ f),
      fun e ↦ t (Finset.mem_insert_of_mem ((show p.2.1 = y from e) ▸ l)),
      (v _ (Finset.mem_insert_of_mem f)).mp (g p m).1,?_⟩
    have lt : M.L x p.2.1 < 5 := M.lt _ _
    change Blue (M.L x p.2.1)
    unfold Red at nr
    unfold Blue
    omega
  obtain ⟨p,g,t⟩ := exists_seq_of_forall_finset_exists good rel more
  let lab (x y : X) : Fin 5 := ⟨M.L x y,M.lt _ _⟩
  obtain ⟨f,⟨r,k,c,d⟩,inc,hom⟩ := thin fun i j ↦
    (lab (p i).1 (p j).2.1,lab (p j).1 (p i).2.1,lab (p i).1 (p j).1,lab (p i).2.1 (p j).2.1)
  let x i := (p (f i)).1
  let y i := (p (f i)).2.1
  have eq (i j : ℕ) (lt : i < j) : M.L (x i) (y j) = r.val ∧ M.L (x j) (y i) = k.val ∧
      M.L (x i) (x j) = c.val ∧ M.L (y i) (y j) = d.val :=
    ⟨congrArg (fun z ↦ z.1.val) (hom _ _ lt),congrArg (fun z ↦ z.2.1.val) (hom _ _ lt),
     congrArg (fun z ↦ z.2.2.1.val) (hom _ _ lt),congrArg (fun z ↦ z.2.2.2.val) (hom _ _ lt)⟩
  obtain ⟨_,_,u,v,h,l⟩ := t _ _ (inc (show 0 < 1 by decide))
  have r' : Red r.val := (eq 0 1 (by decide)).1 ▸ (show Red (M.L (x 0) (y 1)) from h)
  have k' : Blue k.val := (eq 0 1 (by decide)).2.1 ▸ (show Blue (M.L (x 1) (y 0)) from l)
  have c' := blueOfConstant (M := M) (x := x) (d := c) u (fun _ _ lt ↦ (eq _ _ lt).2.2.1)
  have d' := blueOfConstant (M := M) (x := y) (d := d) v (fun _ _ lt ↦ (eq _ _ lt).2.2.2)
  exact ⟨fun i ↦ x (2*i),fun i ↦ y (2*i+1),r.val,k.val,c.val,d.val,
    (fun i ↦ (p (f (2*i))).2.2),(fun i ↦ insert (x (2*i+1)) (p (f (2*i+1))).2.2),
    ⟨r',k',c',d',fun _ _ lt ↦
    ⟨(eq _ _ (by omega)).2.2.1,(eq _ _ (by omega)).2.2.2⟩,fun _ _ le ↦ (eq _ _ (by omega)).1,
    fun _ _ lt ↦ (eq _ _ (by omega)).2.1⟩,fun i ↦ ⟨(g _).2.2.1,(g _).2.2.2⟩,
    fun _ _ lt ↦ ⟨⟨(t _ _ (inc (by omega))).1,(t _ _ (inc (by omega))).2.1⟩,
      Finset.mem_insert_of_mem (t _ _ (inc (by omega))).1,
      Finset.mem_insert_of_mem (t _ _ (inc (by omega))).2.1⟩⟩

end PageCover
end RACatalog.S0N2.RA79
