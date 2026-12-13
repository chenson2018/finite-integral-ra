/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MixedReturn

/-! # Two consecutive asymmetric contacts between opposite ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion PageCover
variable {T : Type*} {M : code.Rep T} {X Y Z : T → Prop} {b : ℕ}


private def Cross (M : code.Rep T) (x y z w : T) :=
  x ≠ z ∧ y ≠ w ∧ Red (M.L x w) ∧ Blue (M.L z y)

private theorem commonChain (no : ¬ MixedHalf M) (x y : ℕ → T)
    (h : ∀ i j, i < j → Cross M (x i) (y i) (x j) (y j)) :
    ∃ (f : ℕ → ℕ) (b : ℕ), StrictMono f ∧ Blue b ∧
      ∀ i j, i < j → M.L (x (f i)) (x (f j)) = b ∧ M.L (y (f i)) (y (f j)) = b := by
  let lab (x y : T) : Fin 5 := ⟨M.L x y,M.lt _ _⟩
  obtain ⟨f,⟨r,k,c,d⟩,inc,hom⟩ := thin fun i j ↦
    (lab (x i) (y j),lab (x j) (y i),lab (x i) (x j),lab (y i) (y j))
  have eq (i j : ℕ) (lt : i < j) : M.L (x (f i)) (y (f j)) = r.val ∧
      M.L (x (f j)) (y (f i)) = k.val ∧ M.L (x (f i)) (x (f j)) = c.val ∧
      M.L (y (f i)) (y (f j)) = d.val :=
    ⟨congrArg (fun z ↦ z.1.val) (hom _ _ lt),congrArg (fun z ↦ z.2.1.val) (hom _ _ lt),
     congrArg (fun z ↦ z.2.2.1.val) (hom _ _ lt),congrArg (fun z ↦ z.2.2.2.val) (hom _ _ lt)⟩
  have blue (p : ℕ → T) (a : Fin 5) (n : p (f 0) ≠ p (f 1))
      (e : ∀ i j, i < j → M.L (p (f i)) (p (f j)) = a.val) : Blue a.val := by
    have nz := mt (M.eq_zero_iff _ _).mp n
    rw [e 0 1 (by decide)] at nz
    have nr : ¬ Red a.val := fun z ↦ comparable M z (e 0 1 (by decide)) (e 0 2 (by decide))
      (by rw [e 1 2 (by decide)]; exact z)
    unfold Red at nr
    unfold Blue
    omega
  obtain ⟨u,v,l,m⟩ := h _ _ (inc (show 0 < 1 by decide))
  rw [(eq 0 1 (by decide)).1] at l
  rw [(eq 0 1 (by decide)).2.1] at m
  have a := blue x c u (fun _ _ lt ↦ (eq _ _ lt).2.2.1)
  have b := blue y d v (fun _ _ lt ↦ (eq _ _ lt).2.2.2)
  have same : c.val = d.val := by
    by_contra bad
    exact no ⟨fun i ↦ x (f (2*i)),fun i ↦ y (f (2*i+1)),r.val,k.val,c.val,d.val,
      ⟨l,m,a,b,fun _ _ lt ↦ ⟨(eq _ _ (by omega)).2.2.1,(eq _ _ (by omega)).2.2.2⟩,
        fun _ _ le ↦ (eq _ _ (by omega)).1,fun _ _ lt ↦ (eq _ _ (by omega)).2.1⟩,bad⟩
  exact ⟨f,c.val,inc,a,fun i j t ↦ ⟨(eq i j t).2.2.1,(eq i j t).2.2.2.trans same.symm⟩⟩

theorem PageCover.mixedOfChain (k : Blue b) (x : EndFrom M X Y (7 - b))
    (y : From M Y (fun t ↦ ¬ X t ∧ Z t)) (z : EndFrom M Z (fun t ↦ ¬ Y t) b) :
    MixedHalf M := by
  classical
  by_contra no
  let good (p : T × T × T) := Y p.1 ∧ (¬ X p.2.1 ∧ Z p.2.1) ∧ ¬ Y p.2.2
  let rel (p q : T × T × T) := Cross M p.1 p.2.1 q.1 q.2.1 ∧
    Cross M p.2.1 p.2.2 q.2.1 q.2.2 ∧
    (Red (M.L p.1 q.1) ∨ M.L p.1 q.1 = 7 - b) ∧
    (Red (M.L p.2.2 q.2.2) ∨ M.L p.2.2 q.2.2 = b)
  have more (E : Finset (T × T × T)) (g : ∀ p ∈ E, good p) :
      ∃ q, good q ∧ ∀ p ∈ E, rel p q := by
    let F := E.biUnion fun p ↦ {p.1,p.2.1,p.2.2}
    obtain ⟨a,o,ha,ta,ea⟩ := x F
    obtain ⟨c,u,hc,tc⟩ := y F
    obtain ⟨d,v,hd,td,ed⟩ := z F
    have blue {A : T → Prop} {r s : T} (m : r ∈ F) (n : s ∉ F)
        (t : ∀ w ∈ F, A w ↔ Red (M.L w s)) (h : ¬ A r) : Blue (M.L s r) := by
      have nz : M.L s r ≠ 0 := fun e ↦ n (((M.eq_zero_iff _ _).mp e).symm ▸ m)
      have nr : ¬ Red (M.L s r) := fun e ↦ h ((t _ m).mpr (reverseRed M e))
      have lt : M.L s r < 5 := M.lt _ _
      unfold Red at nr
      unfold Blue
      omega
    refine ⟨(a,c,d),⟨ha,hc,hd⟩,fun p m ↦ ?_⟩
    have f : p.1 ∈ F := Finset.mem_biUnion.mpr ⟨p,m,by simp⟩
    have l : p.2.1 ∈ F := Finset.mem_biUnion.mpr ⟨p,m,by simp⟩
    have w : p.2.2 ∈ F := Finset.mem_biUnion.mpr ⟨p,m,by simp⟩
    have ne : p.2.1 ≠ c := fun e ↦ u (e ▸ l)
    obtain ⟨i,⟨j,h⟩,r⟩ := g p m
    exact ⟨⟨fun e ↦ o ((show p.1 = a from e) ▸ f),ne,(tc _ f).mp i,blue l o ta j⟩,
      ⟨ne,fun e ↦ v ((show p.2.2 = d from e) ▸ w),(td _ l).mp h,blue w u tc r⟩,
      ea _ f,ed _ w⟩
  obtain ⟨p,_,t⟩ := exists_seq_of_forall_finset_exists good rel more
  obtain ⟨f,c,inc,h,s⟩ := commonChain no (fun i ↦ (p i).1) (fun i ↦ (p i).2.1)
    (fun _ _ lt ↦ (t _ _ lt).1)
  obtain ⟨g,d,mono,l,r⟩ := commonChain no (fun i ↦ (p (f i)).2.1) (fun i ↦ (p (f i)).2.2)
    (fun _ _ lt ↦ (t _ _ (inc lt)).2.1)
  have lt := mono (show 0 < 1 by decide)
  obtain ⟨i,j⟩ := (t _ _ (inc lt)).2.2
  have eq := (s _ _ lt).2.symm.trans (r 0 1 (by decide)).1
  rw [(s _ _ lt).1] at i
  rw [(r 0 1 (by decide)).2] at j
  unfold Red at i j
  have := br k
  omega

end RACatalog.S0N2.RA79
