/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
public import Solution.Theory.RA79.CutLocal

/-!
# Every red triangle meets a separating block of 79₈₃

On a red triangle at most one point lacks a cofinal role d.
Choose a high point of that role to see the exceptional point in
sign 3-d. The same sign is forced at the other points whenever the
contact is red. Neither the red nor the blue contacts can include
two points of the triangle.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion.Split
variable {X : Type*} {M : code.Rep X} {b d : ℕ}
  {S : Split M b} {x y z : X}

theorem cofinalTest (S : Split M b) (r : Red d) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ h, S.Role h d →
      (∀ t ∈ G, Red (M.L t h) ∨ M.L t h = b) →
      ∀ x ∈ F, S.D x → S.CofinalRole x d → M.L x h = 3-d ∨ M.L x h = b := by
  classical
  have neigh (x) : ∃ y, S.D x → S.D y ∧ M.L x y = d := by
    by_cases e : S.D x
    · obtain ⟨y,q,f⟩ := localSigns e r
      exact ⟨y,fun _ ↦ ⟨q,f⟩⟩
    exact ⟨x,fun f ↦ (e f).elim⟩
  choose y m using neigh
  let G := F ∪ F.image y
  have sub : F ⊆ G := Finset.subset_union_left
  refine ⟨G,sub,fun h p l x i u a ↦ (l x (sub i)).imp_left fun s ↦ ?_⟩
  obtain ⟨v,e⟩ := m x u
  have n : M.L x h ≠ d := by
    intro f
    have hy := contactBelow u a p f v e
    have yh := (l (y x) (Finset.mem_union_right _ (Finset.mem_image_of_mem y i))).resolve_left
      (fun k ↦ rb (reverseRed M k) S.k hy)
    rw [flip M S.k hy] at yh
    have k := S.k
    unfold Blue at k
    omega
  unfold Red at *
  omega

/-- It is enough that the finite sample has at most one exception
to cofinality. -/
theorem twoClasses (S : Split M b) (r : Red d) (F : Finset X)
    (one : ∀ x ∈ F, S.D x → ¬ S.CofinalRole x d →
      ∀ y ∈ F, S.D y → ¬ S.CofinalRole y d → x = y) :
    ∃ h, S.Role h d ∧ ∀ x ∈ F, S.D x → M.L x h = 3-d ∨ M.L x h = b := by
  obtain ⟨G,_,m⟩ := S.cofinalTest r F
  by_cases exc : ∃ x ∈ F, S.D x ∧ ¬ S.CofinalRole x d
  · obtain ⟨x,i,u,n⟩ := exc
    obtain ⟨h,p,e,l,_⟩ := cofinalNeighbours u r n G
    refine ⟨h,p,fun y j v ↦ ?_⟩
    by_cases c : S.CofinalRole y d
    · exact m h p l y j v c
    exact .inl (by rw [← one x i u n y j v c,e])
  obtain ⟨h,_,p,l⟩ := S.highRole r G
  exact ⟨h,p,fun x i u ↦ m h p l x i u (by_contra fun n ↦ exc ⟨x,i,u,n⟩)⟩

theorem triangleFree (u : S.D x) (v : S.D y) (w : S.D z)
    (xy : Red (M.L x y)) (yz : Red (M.L y z)) (zx : Red (M.L z x)) : False := by
  classical
  let F : Finset X := {x,y,z}
  have all (a) (i : a ∈ F) (c) (j : c ∈ F) (ne : a ≠ c) : Red (M.L a c) := by
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at i j
    rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | apply reverseRed M; assumption
  obtain ⟨h,p,f⟩ := S.twoClasses (.inl rfl) F fun a i m n c j k l ↦
    by_contra fun ne ↦ S.independentNotCofinal (.inl rfl) a c ⟨m,n⟩ ⟨k,l⟩ (all a i c j ne)
  have diff {a c} (m : S.D a) (n : S.D c) (e : Red (M.L a c))
      (l : M.L a h = 2 ∨ M.L a h = b) : M.L a h ≠ M.L c h := by
    intro eq
    rcases l with i|i
    · exact sameRed M (.inr i) eq e
    exact belowIndependent p.1 a c ⟨m,i⟩ ⟨n,eq.symm.trans i⟩ e
  have a := f x (by simp [F]) u
  have c := f y (by simp [F]) v
  have k := f z (by simp [F]) w
  have := diff u v xy a
  have := diff v w yz c
  have := diff w u zx k
  omega

theorem meetsTriangle (S : Split M b) (xy : Red (M.L x y))
    (yz : Red (M.L y z)) (zx : Red (M.L z x)) : S.A x ∨ S.A y ∨ S.A z := by
  by_contra! n
  rcases (S.cover x).resolve_left n.1 with v|v
  · exact triangleFree (S := S.swap) v (stays (S := S.swap) v xy n.2.1)
      (stays (S := S.swap) v (reverseRed M zx) n.2.2) xy yz zx
  exact triangleFree v (stays v xy n.2.1) (stays v (reverseRed M zx) n.2.2) xy yz zx

end RACatalog.S0N2.RA79.Deletion.Split

namespace RACatalog.S0N2.RA79
variable {X : Type*} {M : code.Rep X} {A : X → Prop}

/-- A single surviving red triangle guarantees strong connectivity. -/
theorem outsideTriangle (a : Block M A) {p q r} (op : ¬ A p) (oq : ¬ A q) (or' : ¬ A r)
    (pq : Red (M.L p q)) (qr : Red (M.L q r)) (rp : Red (M.L r p))
    {x y} (u : ¬ A x) (v : ¬ A y) : OutsidePath M A 3 x y := by
  by_contra fail
  obtain ⟨S,rfl,_⟩ := splitOfFailure a u v fail
  exact (S.meetsTriangle pq qr rp).elim op (fun h ↦ h.elim oq or')

end RACatalog.S0N2.RA79
