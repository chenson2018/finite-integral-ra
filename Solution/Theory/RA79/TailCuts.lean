/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IndependentEnds

/-!
# Four colours on one side of an independent separator in 79₈₃

If H requires four colours, every sufficiently high point w has a red
edge in H below it. All points of L above w complete this edge, so they
are independent. A single edge works for arbitrarily high members of W.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion

namespace IndependentCut
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z : X}

/-- A finite sample supplies a red edge in H below any sufficiently high point. -/
theorem edgeBelow (b : ℕ) (four : ¬ ColoursOn M H 3) :
    ∃ F : Finset X, ∀ w, Extreme M F b w →
      ∃ u ∈ F, ∃ v ∈ F, H u ∧ H v ∧ Red (M.L u v) ∧ M.L u w = b ∧ M.L v w = b := by
  classical
  by_contra! bad
  choose w top no using bad
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let B (u) := ∀ᶠ F in f, Red (M.L u (w F))
  have block : Block M B := limitBlock M (f := f) w fun _ a ↦ a
  have rest (u) (n : ¬ B u) : ∀ᶠ F in f, u ∈ F ∧ M.L u (w F) = b := by
    have mem : ∀ᶠ F in f, u ∈ F :=
      ((eventually_ge_atTop ({u} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
        fun _ s ↦ s (Finset.mem_singleton_self u)
    have nr : ∀ᶠ F in f, ¬ Red (M.L u (w F)) :=
      Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp n)
    exact (mem.and nr).mono fun F e ↦ ⟨e.1,(top F u e.1).resolve_left e.2⟩
  obtain ⟨c,h⟩ := splitBlock M block
  let g (u) : Fin 3 := if B u then ⟨(c u).val,by omega⟩ else 2
  apply four
  refine ⟨g,fun u v a t r eq ↦ ?_⟩
  have e := congrArg Fin.val eq
  unfold g at e
  split_ifs at e with i j j <;> simp only at e
  · exact h _ _ i j r (Fin.ext e)
  · omega
  · omega
  obtain ⟨F,⟨m,p⟩,n,q⟩ := ((rest u i).and (rest v j)).exists
  exact no F u m v n a t r p q

variable (k : Blue b) (cut : ∀ x y, H x → L y → M.L x y ≠ b)
include k cut

/-- All L points above any common successor of a fixed red edge in H
form an independent set. -/
theorem aboveEdge (a : H x) (c : H y) (r : Red (M.L x y)) :
    Independent M (fun p ↦ L p ∧
      ∃ w, M.L x w = b ∧ M.L y w = b ∧ M.L w p = b) := by
  have hit (p) (lp : L p) (e : ∃ w, M.L x w = b ∧ M.L y w = b ∧ M.L w p = b) :
      M.L y p = M.L x y := by
    obtain ⟨w,i,j,g⟩ := e
    exact (Deletion.cyc r rfl
      (show Red (M.L x p) from by_contra fun n ↦ cut x p a lp (step M k i g n))
      (show Red (M.L y p) from by_contra fun n ↦ cut y p c lp (step M k j g n))).2
  exact fun p q u v ↦ comparable M r (hit p u.1 u.2) (hit q v.1 v.2)

/-- When H needs four colours, L above any sufficiently high point is independent. -/
theorem highIndependent (four : ¬ ColoursOn M H 3) :
    ∃ F : Finset X, ∀ w, Extreme M F b w →
      Independent M (fun p ↦ L p ∧ M.L w p = b) := by
  obtain ⟨F,h⟩ := edgeBelow b four
  refine ⟨F,fun w g p q u v ↦ ?_⟩
  obtain ⟨x,_,y,_,a,c,r,i,j⟩ := h w g
  exact aboveEdge k cut a c r p q ⟨u.1,w,i,j,u.2⟩ ⟨v.1,w,i,j,v.2⟩

variable (cov : ∀ x, L x ∨ H x ∨ W x) (ind : Independent M W)
include cov ind

/-- There is a single independent A in L containing all L successors of
arbitrarily high members w of the separator. Every such w can be taken
on a return through A to a fixed l. If p in A precedes w, both red signs
at p occur above w, and every such witness lies in the separator. -/
theorem commonChain (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z)
    (four : ¬ ColoursOn M H 3) :
    ∃ (l : X) (A : X → Prop), L l ∧ (∀ p, A p → L p) ∧ Independent M A ∧
      ∀ F : Finset X, ∃ w, W w ∧ Extreme M F b w ∧ Red (M.L l w) ∧
        (∃ q, A q ∧ M.L w q = b ∧ M.L q l = b) ∧
        (∀ q, L q → M.L w q = b → A q) ∧
        ∀ p, A p → M.L p w = b → ∀ d, Red d →
          (∃ s, W s ∧ M.L p s = d ∧ M.L w s = b) ∧
          ∀ s, M.L p s = d → M.L w s = b → W s := by
  classical
  obtain ⟨l,a,more⟩ := reaches k cov cut ind lx c hx hz nz
  obtain ⟨E,test⟩ := edgeBelow b four
  choose w q m using fun F ↦ more (E ∪ F)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have pairs : ∀ᶠ F in f, ∃ i j : ↥E, H i ∧ H j ∧ Red (M.L i j) ∧
      M.L i (w F) = b ∧ M.L j (w F) = b := by
    apply Eventually.of_forall
    intro F
    obtain ⟨u,g,v,h,s⟩ := test (w F) fun t e ↦ (m F).2.2.1 t (Finset.mem_union_left _ e)
    exact ⟨⟨u,g⟩,⟨v,h⟩,s⟩
  obtain ⟨i,rest⟩ := Ultrafilter.eventually_exists_iff.mp pairs
  obtain ⟨j,good⟩ := Ultrafilter.eventually_exists_iff.mp rest
  obtain ⟨_,u,v,r,_⟩ := good.exists
  let A (p) := L p ∧ ∃ t, M.L i t = b ∧ M.L j t = b ∧ M.L t p = b
  have chain : Independent M A := aboveEdge k cut u v r
  refine ⟨l,A,a,fun _ h ↦ h.1,chain,fun F ↦ ?_⟩
  have big : ∀ᶠ G in f, F ⊆ G :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  obtain ⟨G,sub,_,_,_,e,g⟩ := (big.and good).exists
  obtain ⟨ww,lq,hi,lw,wq,ql,_⟩ := m G
  have add (p) (lp : L p) (wp : M.L (w G) p = b) : A p := ⟨lp,w G,e,g,wp⟩
  refine ⟨w G,ww,fun t s ↦ hi t (Finset.mem_union_right _ (sub s)),lw,
    ⟨q G,add _ lq wq,wq,ql⟩,add,fun p ap pw d rd ↦ ?_⟩
  have rule (s) (ps : M.L p s = d) (ws : M.L (w G) s = b) : W s := by
    have red : Red (M.L p s) := ps.symm ▸ rd
    exact ((cov s).resolve_left fun ls ↦ chain p s ap (add _ ls ws) red).resolve_left
      fun hs ↦ noMiddle k cov cut ind ap.1 ww hs pw ws red
  obtain ⟨s,ps,ws⟩ := mixed M k pw rd
  exact ⟨⟨s,rule s ps ws,ps,ws⟩,rule⟩

end IndependentCut
end RACatalog.S0N2.RA79
