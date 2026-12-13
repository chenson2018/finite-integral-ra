/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HalfGraphRing

/-! # Interleaving on mixed half-graphs -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion
variable {X : Type*} {M : code.Rep X} {x y z : ℕ → X} {a b : ℕ}

/-- Both chains run in the same direction, regardless of the blue cross label. -/
def ParallelHalf (M : code.Rep X) :=
  ∃ (x y : ℕ → X) (a b c : ℕ), OrderedHalfGraph M x y a b c c

theorem StrictHalf.parallel {c : ℕ} (h : StrictHalf M x y a b) (blue : Blue c)
    (u : ∀ i j, i < j → M.L (x i) (x j) = c)
    (v : ∀ i j, i < j → M.L (y i) (y j) = c) : ParallelHalf M :=
  ⟨fun i ↦ x (2*i+1),fun i ↦ y (2*i+2),a,b,c,h.red,h.blue,blue,blue,
   fun _ _ lt ↦ ⟨u _ _ (by omega),v _ _ (by omega)⟩,h.extract.early,h.extract.late⟩

/-- Any choice of reverse midpoints interleaves with the second chain
after thinning, provided there is neither a root nor a parallel half-graph.
Against the first chain one gets a new mixed half-graph or a blue matching
with constant red signs on each side of the diagonal. -/
theorem OrderedHalfGraph.interleave (h : OrderedHalfGraph M x y a b b (7 - b))
    (no : ¬ AnchoredHalf M) (np : ¬ ParallelHalf M)
    (m : ∀ i, M.L (y i) (z i) = b ∧ M.L (z i) (x i) = b) :
    ∃ (g : ℕ → ℕ) (e : ℕ), StrictMono g ∧
      OrderedHalfGraph M (x ∘ g) (y ∘ g) a b b (7 - b) ∧
      (∀ i j, i < j → M.L (z (g j)) (y (g i)) = b ∧
        M.L (y (g j)) (z (g i)) = b ∧ M.L (z (g i)) (z (g j)) = 7 - b) ∧
      Red e ∧ (∀ i j, i < j → M.L (z (g i)) (x (g j)) = e) ∧
      (StrictHalf M (z ∘ g) (x ∘ g) e b ∨
       ∃ f, Red f ∧ ∀ i j, i < j → M.L (z (g j)) (x (g i)) = f) := by
  have half : HalfGraph M x y a b :=
    ⟨⟨b,h.blue,fun _ _ lt ↦ (h.chains _ _ lt).1⟩,
     ⟨7 - b,h.second,fun _ _ lt ↦ (h.chains _ _ lt).2⟩,h.red,h.blue,h.early,h.late⟩
  let l (x y : X) : Fin 5 := ⟨M.L x y,M.lt _ _⟩
  obtain ⟨g,⟨c,d,e,f,k⟩,inc,t⟩ := thin fun i j ↦
    (l (y i) (z j),l (y j) (z i),l (z i) (x j),l (z j) (x i),l (z i) (z j))
  let w := z ∘ g
  have eq (i j : ℕ) (lt : i < j) :
      M.L (y (g i)) (w j) = c.val ∧ M.L (y (g j)) (w i) = d.val ∧
      M.L (w i) (x (g j)) = e.val ∧ M.L (w j) (x (g i)) = f.val ∧
      M.L (w i) (w j) = k.val :=
    ⟨congrArg (fun u ↦ u.1.val) (t i j lt),congrArg (fun u ↦ u.2.1.val) (t i j lt),
     congrArg (fun u ↦ u.2.2.1.val) (t i j lt),congrArg (fun u ↦ u.2.2.2.1.val) (t i j lt),
     congrArg (fun u ↦ u.2.2.2.2.val) (t i j lt)⟩
  have mid (i) : M.L (y (g i)) (w i) = b ∧ M.L (w i) (x (g i)) = b := m (g i)
  have xx (i j) (lt : i < j) := (h.chains _ _ (inc lt)).1
  have yy (i j) (lt : i < j) := (h.chains _ _ (inc lt)).2
  have ww (i j) (lt : i < j) := (eq _ _ lt).2.2.2.2
  have bk : Blue k.val := by
    have nz : k.val ≠ 0 := by
      intro hk
      have same := (M.eq_zero_iff _ _).mp ((ww 0 1 (by decide)).trans hk)
      exact (inc (show 0 < 1 by decide)).ne (half.uniqueIndex (mid 0).1 (mid 0).2
        (same.symm ▸ (mid 1).1) (same.symm ▸ (mid 1).2))
    have nr : ¬ Red k.val := fun r ↦ comparable M r (ww 0 1 (by decide))
      (ww 0 2 (by decide)) ((ww 1 2 (by decide)).symm ▸ r)
    unfold Red at nr
    unfold Blue
    omega
  have bx : BlueChain M (x ∘ g) := ⟨b,h.blue,xx⟩
  have by' : BlueChain M (y ∘ g) := ⟨7 - b,h.second,yy⟩
  have bw : BlueChain M w := ⟨k.val,bk,ww⟩
  have xy : StrictHalf M (x ∘ g) (y ∘ g) a b :=
    ⟨bx,by',h.red,h.blue,fun _ _ lt ↦ h.early _ _ (inc lt).le,fun _ _ lt ↦ h.late _ _ (inc lt)⟩
  have re : Red e.val := by
    rw [← (eq 0 1 (by decide)).2.2.1]
    exact diagonal M h.blue (mid 0).2 (xx 0 1 (by decide))
      (h.late _ _ (inc (by decide))) (mid 0).1
  have rd : ¬ Red d.val := fun red ↦ no (xy.root (p := w 0)
    (fun i lt ↦ (eq _ _ lt).2.2.1.symm ▸ re)
    (fun i lt ↦ reverseRed M ((eq _ _ lt).2.1.symm ▸ red)))
  have yw (i j) (lt : i < j) : M.L (y (g j)) (w i) = b := by
    have rev := flip M h.second (yy _ _ lt)
    have := h.blue
    exact step M h.blue (rev.trans (by omega)) (mid i).1 (by rw [(eq _ _ lt).2.1]; exact rd)
  have rc : ¬ Red c.val := by
    intro red
    have yz : StrictHalf M (y ∘ g) w c.val b :=
      ⟨by',bw,red,h.blue,fun _ _ lt ↦ (eq _ _ lt).1,fun _ _ lt ↦ yw _ _ lt⟩
    have bf : Blue f.val := by
      have nz : f.val ≠ 0 := fun hf ↦ half.outside (mid 1).1 (mid 1).2
        (.inl ⟨g 0,((M.eq_zero_iff _ _).mp ((eq 0 1 (by decide)).2.2.2.1.trans hf)).symm⟩)
      have nr : ¬ Red f.val := fun r ↦ no (yz.root (p := x (g 0))
        (fun i lt ↦ (half.redIff _ _).mpr (inc lt).le)
        (fun i lt ↦ reverseRed M ((eq _ _ lt).2.2.2.1.symm ▸ r)))
      unfold Red at nr
      unfold Blue
      omega
    have wx : StrictHalf M w (x ∘ g) e.val f.val :=
      ⟨bw,bx,re,bf,fun _ _ lt ↦ (eq _ _ lt).2.2.1,fun _ _ lt ↦ (eq _ _ lt).2.2.2.1⟩
    have := h.blue
    by_cases u : k.val = b
    · exact np (wx.parallel h.blue (fun _ _ lt ↦ (ww _ _ lt).trans u) xx)
    exact np (yz.parallel h.second yy (fun _ _ lt ↦ (ww _ _ lt).trans (by omega)))
  have wy (i j) (lt : i < j) : M.L (w j) (y (g i)) = b := by
    apply step M h.blue (mid j).2 (h.late _ _ (inc lt))
    intro r
    exact rc ((eq _ _ lt).1 ▸ reverseRed M r)
  have back (i j) (lt : i < j) : M.L (w j) (w i) = b := by
    apply step M h.blue (wy _ _ lt) (mid i).1
    intro r
    have red := reverseRed M r
    rw [ww _ _ lt] at red
    unfold Red at red
    omega
  refine ⟨g,e.val,inc,⟨h.red,h.blue,h.first,h.second,fun _ _ lt ↦ h.chains _ _ (inc lt),
    fun _ _ le ↦ h.early _ _ (inc.monotone le),fun _ _ lt ↦ h.late _ _ (inc lt)⟩,
    fun _ _ lt ↦ ⟨wy _ _ lt,yw _ _ lt,flip M h.blue (back _ _ lt)⟩,
    re,fun _ _ lt ↦ (eq _ _ lt).2.2.1,?_⟩
  by_cases r : Red f.val
  · exact .inr ⟨f.val,r,fun _ _ lt ↦ (eq _ _ lt).2.2.2.1⟩
  exact .inl ⟨bw,bx,re,h.blue,fun _ _ lt ↦ (eq _ _ lt).2.2.1,
    fun i j lt ↦ step M h.blue (back _ _ lt) (mid j).2 (by
      change ¬ Red (M.L (w i) (x (g j)))
      rw [(eq _ _ lt).2.2.2.1]
      exact r)⟩

end RACatalog.S0N2.RA79
