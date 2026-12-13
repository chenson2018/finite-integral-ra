/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndCentres

/-! # Opposite chain directions when both ends avoid a middle support -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.EndReturn
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M} {b d : ℕ}

theorem leafHalf (m : EndReturn A B C b d)
    (miss : EndFrom M B.val (fun z ↦ ¬ C.val z) b)
    (w : Samples M C.val B.val (fun F z ↦ ¬ A.val z ∧ ¬ C.val z ∧
      ∀ t ∈ F, ¬ A.val t → Red (M.L t z) ∨ M.L t z = 7 - b)) :
    ∃ (x y : ℕ → X) (a : ℕ), OrderedHalfGraph M x y a (7 - b) (7 - b) b := by
  have p : Samples M B.val (fun z ↦ ¬ C.val z)
      (fun F z ↦ ¬ B.val z ∧ ¬ C.val z ∧ ∀ t ∈ F, Red (M.L t z) ∨ M.L t z = b) := by
    classical
    obtain ⟨E,e⟩ := forcesNotOfNotFrom (noSelf B)
    intro F
    obtain ⟨z,o,n,t,r⟩ := miss (F ∪ E)
    exact ⟨z,fun i ↦ o (by simp [i]),n,fun x i ↦ t x (by simp [i]),
      e z (fun i ↦ o (by simp [i])) (fun x i ↦ t x (by simp [i])),n,fun x i ↦ r x (by simp [i])⟩
  obtain ⟨x,y,a,k,c,e,F,G,q,t,u⟩ := w.asymmetric p
  have n := (t 1).1.2.2 _ (u 0 1 (by decide)).1.1 (t 0).1.1
  have l := (t 1).2.2.2 _ (u 0 1 (by decide)).2.2
  rw [(q.chains 0 1 (by decide)).1] at n
  rw [(q.chains 0 1 (by decide)).2] at l
  have s := m.order (t 0).2.1 (t 0).2.2.1 (t 1).1.1 (t 1).1.2.1
  rw [q.late 1 0 (by decide)] at s
  have := q.first
  have := q.second
  have := q.blue
  have := m.blue
  unfold Red at n l
  have g : k = 7 - b := by omega
  have h : c = 7 - b := by omega
  have j : e = b := by omega
  exact ⟨x,y,a,by rwa [g,h,j] at q⟩

def LeafSample (A B C : Vertex M) (b : ℕ) :=
  Samples M C.val B.val (fun F z ↦ ¬ A.val z ∧ ¬ C.val z ∧
    ∀ t ∈ F, ¬ A.val t → Red (M.L t z) ∨ M.L t z = 7 - b)

theorem leafSample (m : EndReturn A B C b d)
    (no : ¬ From M C.val (fun z ↦ A.val z ∧ B.val z)) :
    LeafSample A B C b ∨ LeafSample B A C (7 - b) := by
  classical
  unfold LeafSample
  apply or_iff_not_imp_left.mpr
  intro p
  obtain ⟨E,e⟩ := not_forall.mp p
  obtain ⟨G,g⟩ := (forcesNotOfNotFrom (noSelf C)).both (forcesNotOfNotFrom no)
  intro F
  obtain ⟨_,_,_,_,w,o,_,hw,wl,i,j,t⟩ := m.sample (E ∪ F ∪ G)
  obtain ⟨cw,ab⟩ := g w (fun z ↦ o (by simp [z])) (fun x z ↦ t x (by simp [z]))
  have aw : A.val w := by
    by_contra n
    refine e ⟨w,fun z ↦ o (by simp [z]),((m.cover w).resolve_left n).resolve_right cw,
      fun x z ↦ t x (by simp [z]),n,cw,fun x z ax ↦ ?_⟩
    obtain ⟨a,k⟩ := i x (by simp [z])
    exact or_iff_not_imp_left.mpr fun r ↦ step M (br m.blue)
      (k.resolve_left (mt a.mpr ax)) (flip M m.blue wl) r
  refine ⟨w,fun z ↦ o (by simp [z]),aw,fun x z ↦ t x (by simp [z]),
    fun bw ↦ ab ⟨aw,bw⟩,cw, fun x z bx ↦ ?_⟩
  obtain ⟨a,k⟩ := j x (by simp [z])
  rw [bd m.blue]
  exact or_iff_not_imp_left.mpr fun r ↦ step M m.blue (k.resolve_left (mt a.mpr bx)) hw r

theorem leafCases (m : EndReturn A B C b d)
    (l : EndFrom M A.val (fun z ↦ ¬ C.val z) (7 - b))
    (h : EndFrom M B.val (fun z ↦ ¬ C.val z) b)
    (no : ¬ From M C.val (fun z ↦ A.val z ∧ B.val z)) :
    ∃ (x y : ℕ → X) (a k : ℕ), OrderedHalfGraph M x y a (7-k) (7-k) k := by
  rcases m.leafSample no with p|s
  · obtain ⟨x,y,a,q⟩ := m.leafHalf h p
    exact ⟨x,y,a,b,q⟩
  obtain ⟨x,y,a,q⟩ := m.reverse.leafHalf l s
  exact ⟨x,y,a,7 - b,q⟩

end RACatalog.S0N2.RA79.PageCover.Vertex.EndReturn
namespace RACatalog.S0N2.RA79
open Deletion PageCover
variable {X : Type*} {M : code.Rep X} {b c : ℕ}

def MixedHalf (M : code.Rep X) :=
  ∃ (x y : ℕ → X) (a b c d : ℕ), OrderedHalfGraph M x y a b c d ∧ c ≠ d

private theorem sameChain (no : ¬ MixedHalf M) (x y : ℕ → X) (k : Blue b)
    (n : ∀ i j, i < j → x i ≠ x j)
    (h : ∀ i j, i < j → Red (M.L (x i) (y j)) ∧ Blue (M.L (x j) (y i)) ∧
      M.L (y i) (y j) = b) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j, i < j → M.L (x (f i)) (x (f j)) = b := by
  let lab (x y : X) : Fin 5 := ⟨M.L x y,M.lt _ _⟩
  obtain ⟨f,⟨a,l,d⟩,inc,hom⟩ := thin fun i j ↦
    (lab (x i) (y j),lab (x j) (y i),lab (x i) (x j))
  have eq (i j : ℕ) (lt : i < j) : M.L (x (f i)) (y (f j)) = a.val ∧
      M.L (x (f j)) (y (f i)) = l.val ∧ M.L (x (f i)) (x (f j)) = d.val :=
    ⟨congrArg (fun z ↦ z.1.val) (hom _ _ lt),congrArg (fun z ↦ z.2.1.val) (hom _ _ lt),
      congrArg (fun z ↦ z.2.2.val) (hom _ _ lt)⟩
  have t := eq 0 1 (by decide)
  have u := inc (show 0 < 1 by decide)
  obtain ⟨r,s,_⟩ := h _ _ u
  rw [t.1] at r
  rw [t.2.1] at s
  have blue : Blue d.val := by
    have nz := mt (M.eq_zero_iff _ _).mp (n _ _ u)
    rw [t.2.2] at nz
    have nr : ¬ Red d.val := fun z ↦ comparable M z t.2.2 (eq 0 2 (by decide)).2.2
      (by rw [(eq 1 2 (by decide)).2.2]; exact z)
    unfold Red at nr
    unfold Blue
    omega
  have e : d.val = b := by
    by_contra bad
    exact no ⟨fun i ↦ x (f (2*i)),fun i ↦ y (f (2*i+1)),a.val,l.val,d.val,b,
      ⟨r,s,blue,k,fun _ _ lt ↦ ⟨(eq _ _ (by omega)).2.2,
        (h _ _ (inc (by omega))).2.2⟩,
        fun _ _ le ↦ (eq _ _ (by omega)).1,fun _ _ lt ↦ (eq _ _ (by omega)).2.1⟩,bad⟩
  exact ⟨f,inc,fun i j z ↦ (eq i j z).2.2.trans e⟩

namespace PageCover.Vertex
variable {A B C : Vertex M} {d : ℕ}

private theorem endTests (h : EndFrom M B.val (fun z ↦ ¬ C.val z) b) (F : Finset X) :
    ∃ y, ¬ B.val y ∧ ¬ C.val y ∧ ∀ x ∈ F, (B.val x ↔ Red (M.L x y)) ∧
      (Red (M.L x y) ∨ M.L x y = b) := by
  classical
  obtain ⟨E,e⟩ := forcesNotOfNotFrom (noSelf B)
  obtain ⟨z,o,n,t,r⟩ := h (F ∪ E)
  exact ⟨z,e z (fun i ↦ o (by simp [i])) (fun x i ↦ t x (by simp [i])),n,
    fun x i ↦ ⟨t x (by simp [i]),r x (by simp [i])⟩⟩

theorem mixedOfDouble (l : EndFrom M A.val (fun z ↦ ¬ C.val z) c)
    (h : EndFrom M B.val (fun z ↦ ¬ C.val z) b)
    (k : Blue b) (v : Blue c) (ne : b ≠ c)
    (w : From M C.val (fun z ↦ A.val z ∧ B.val z)) : MixedHalf M := by
  classical
  by_contra no
  let good (p : X × X × X) := A.val p.1 ∧ B.val p.1 ∧
    (¬ A.val p.2.1 ∧ ¬ C.val p.2.1) ∧ (¬ B.val p.2.2 ∧ ¬ C.val p.2.2)
  let pair (x y z t : X) (r : ℕ) :=
    Red (M.L x t) ∧ Blue (M.L z y) ∧ M.L y t = r
  let rel (p q : X × X × X) := p.1 ≠ q.1 ∧
    pair p.1 p.2.1 q.1 q.2.1 c ∧ pair p.1 p.2.2 q.1 q.2.2 b
  have more (E : Finset (X × X × X)) (g : ∀ p ∈ E, good p) :
      ∃ q, good q ∧ ∀ p ∈ E, rel p q := by
    let F := E.biUnion fun p ↦ {p.1,p.2.1,p.2.2}
    obtain ⟨x,o,⟨ax,bx⟩,t⟩ := w F
    obtain ⟨y,a,u,s⟩ := endTests l F
    obtain ⟨z,j,i,r⟩ := endTests h F
    have blue (m : X) (f : m ∈ F) (n : ¬ C.val m) : Blue (M.L x m) := by
      have nz : M.L x m ≠ 0 := fun e ↦ o (((M.eq_zero_iff _ _).mp e).symm ▸ f)
      have nr : ¬ Red (M.L x m) := fun e ↦ n ((t _ f).mpr (reverseRed M e))
      have lt : M.L x m < 5 := M.lt _ _
      unfold Red at nr
      unfold Blue
      omega
    refine ⟨(x,y,z),⟨ax,bx,⟨a,u⟩,j,i⟩,fun p m ↦ ?_⟩
    have f : p.1 ∈ F := Finset.mem_biUnion.mpr ⟨p,m,by simp⟩
    have f₁ : p.2.1 ∈ F := Finset.mem_biUnion.mpr ⟨p,m,by simp⟩
    have f₂ : p.2.2 ∈ F := Finset.mem_biUnion.mpr ⟨p,m,by simp⟩
    obtain ⟨ap,bp,⟨ay,cy⟩,bz,cz⟩ := g p m
    exact ⟨fun e ↦ o ((show p.1 = x from e) ▸ f),
      ⟨(s _ f).1.mp ap,blue _ f₁ cy,(s _ f₁).2.resolve_left (mt (s _ f₁).1.mpr ay)⟩,
      (r _ f).1.mp bp,blue _ f₂ cz,(r _ f₂).2.resolve_left (mt (r _ f₂).1.mpr bz)⟩
  obtain ⟨p,_,t⟩ := exists_seq_of_forall_finset_exists good rel more
  obtain ⟨f,inc,u⟩ := sameChain no (fun i ↦ (p i).1) (fun i ↦ (p i).2.1) v
    (fun _ _ lt ↦ (t _ _ lt).1) (fun _ _ lt ↦ (t _ _ lt).2.1)
  obtain ⟨g,mono,s⟩ := sameChain no (fun i ↦ (p (f i)).1) (fun i ↦ (p (f i)).2.2) k
    (fun _ _ lt ↦ (t _ _ (inc lt)).1) (fun _ _ lt ↦ (t _ _ (inc lt)).2.2)
  exact ne ((s 0 1 (by decide)).symm.trans (u _ _ (mono (show 0 < 1 by decide))))

theorem EndReturn.mixedOfMiss (m : EndReturn A B C b d)
    (l : EndFrom M A.val (fun z ↦ ¬ C.val z) (7 - b))
    (h : EndFrom M B.val (fun z ↦ ¬ C.val z) b) : MixedHalf M := by
  by_cases p : From M C.val (fun z ↦ A.val z ∧ B.val z)
  · exact mixedOfDouble l h m.blue (br m.blue) (by have := m.blue; omega) p
  obtain ⟨x,y,a,k,q⟩ := m.leafCases l h p
  exact ⟨x,y,a,7-k,7-k,k,q,by have := q.second; omega⟩

end PageCover.Vertex
end RACatalog.S0N2.RA79
