/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PentagonProof
public import Solution.Theory.RA79.MixedSamples
public import Solution.Theory.RA79.HighPentagonSplit

/-! # The high contact graph contains three pairwise contacts -/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn.HighGraph
open Filter PairSamples
variable {X : Type*} {M : code.Rep X} {b : ℕ}

noncomputable def law (P : Node M b) := (PageCover.Probe.U X).map P.val.val

theorem lawAtEnd (P : Node M b) : AtEnd M b (law P) := fun E ↦ P.property E

theorem lawLabel (P Q : Node M b) : first M (law P) (law Q) = P.val.L Q.val := by
  have g := PairSamples.read M (law P) (law Q)
  change ∀ᶠ i in PageCover.Probe.U X, ∀ᶠ j in PageCover.Probe.U X,
    M.L (P.val.val i) (Q.val.val j) = _ at g
  obtain ⟨_,u,v⟩ := (g.and (PageCover.Probe.labels P.val Q.val)).exists
  obtain ⟨_,d,e⟩ := (u.and v).exists
  exact d.symm.trans e

end RACatalog.S0N2.RA79.EndColumn.HighGraph

namespace RACatalog.S0N2.RA79.Pentagon
open Filter Deletion PairSamples EndColumn.HighGraph
noncomputable section
variable {X : Type*} {M : code.Rep X} {b a : ℕ}

private def turn (b a : ℕ) := if a = 3 then b else if a = 4 then 7 - b else a

private theorem back (k : Blue b) (a : ℕ) : turn b (turn b a) = a := by
  unfold turn Blue at *
  split_ifs <;> omega

private theorem red (r : Red a) (b : ℕ) : turn b a = a := by
  rcases r with rfl|rfl <;> rfl

private theorem preserves (k : Blue b) {x y z : ℕ} (f : x < 5) (g : y < 5) (h : z < 5)
    (e : code.cyc x y z = true) : code.cyc (turn b x) (turn b y) (turn b z) = true := by
  have all : ∀ i j l : Fin 5, code.cyc i j l = true →
      code.cyc (turn b i) (turn b j) (turn b l) = true := by
    rcases k with rfl|rfl <;> decide +kernel
  exact all ⟨x,f⟩ ⟨y,g⟩ ⟨z,h⟩ e

private theorem hitPattern (k : Blue b) {P : V → Node M b} (r : Ring P) (i j : V) :
    (j.val = (i.val + 1) % 5 ∨ j.val = (i.val + 4) % 5) ↔
      turn b ((P i).val.L (P j).val) < 3 := by
  have split : ∀ i j : V, j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 := by decide
  have e : ∀ i j : V, (j.val = (i.val + 1) % 5 ∨ j.val = (i.val + 4) % 5) ↔
      j = i+1 ∨ j = i+4 := by decide
  rw [e]
  have yes (x y : Node M b) (u : Hit x y) : turn b (x.val.L y.val) < 3 := by
    rw [red u]
    rcases u with h|h <;> omega
  have no (x y : Node M b) (u : Gap x y) : ¬ turn b (x.val.L y.val) < 3 := by
    rw [u.1]
    rcases k with rfl|rfl <;> decide
  constructor
  · rintro (rfl|rfl)
    · exact yes _ _ (r.step i).1
    have u := (r.step (i+4)).2
    rw [show i+4+1 = i from (show ∀ t : V, t+4+1 = t by decide) i] at u
    exact yes _ _ u
  intro h
  rcases split i j with rfl|rfl|rfl|rfl|rfl
  · have e := PairSamples.triangle M (law (P j)) (law (P j))
      (law (P j))
    rw [lawLabel] at e
    have t := (rangeFirst ((lawAtEnd (P j)).escapes k) M (law (P j))).1
    rw [lawLabel] at t
    have u : (P j).val.L (P j).val < 3 := by
      unfold turn at h
      unfold Blue at k
      split_ifs at h <;> omega
    rcases (show (P j).val.L (P j).val = 1 ∨ (P j).val.L (P j).val = 2 by omega) with a|a <;>
      rw [a] at e <;> contradiction
  · exact .inl rfl
  · exact (no _ _ (r.skip i) h).elim
  · have g := (r.skip (i+3)).symm
    rw [show i+3+2 = i from (show ∀ t : V, t+3+2 = t by decide) i] at g
    exact (no _ _ g h).elim
  exact .inr rfl

private theorem assembled (P : V → Node M b) (L W : G → Ultrafilter X) :
    ∃ S : I → Ultrafilter X, (∀ v, S (high v) = law (P v)) ∧
      (∀ t, S (low t) = L t) ∧ ∀ t, S (mid t) = W t := by
  let S (i : I) := if h : i.val < 5 then law (P ⟨i.val,h⟩) else
    if i.val % 2 = 1 then L ⟨(i.val - 5) / 2,by omega⟩ else W ⟨(i.val - 5) / 2,by omega⟩
  refine ⟨S,fun _ ↦ by simp [S,high],fun t ↦ ?_,fun t ↦ ?_⟩
  · simp only [S,low,dite_eq_right (show ¬ 5 + 2*t.val < 5 by omega),
      ite_eq_left (show (5 + 2*t.val) % 2 = 1 by omega)]
    congr 1
    apply Fin.ext
    simp
  simp only [S,mid,dite_eq_right (show ¬ 6 + 2*t.val < 5 by omega),
    ite_eq_right (show (6 + 2*t.val) % 2 ≠ 1 by omega)]
  congr 1
  apply Fin.ext
  simp only
  omega


private theorem nonred {a : ℕ} (pos : 0 < a) (t : code.cyc a a a = true) : ¬ a < 3 := by
  intro lt
  rcases (show a = 1 ∨ a = 2 by omega) with e|e <;> rw [e] at t <;> contradiction

private theorem allowed {P : V → Node M b} (k : Blue b) (r : Ring P) (S : I → Ultrafilter X)
    (u : ∀ v, S (high v) = law (P v))
    (lo : ∀ t, AtEnd M (7 - b) (S (low t))) (f : ∀ i, Escapes (S i)) (i j : I) :
    ¬ banned i j (turn b (first M (S i) (S j))) := by
  rintro (⟨rfl,t⟩|⟨h,t⟩|⟨h,g,t⟩|⟨h,g,t⟩|⟨h,g,t⟩)
  · apply nonred (rangeFirst (f i) M (S i)).1 (triangle M (S i) (S i) (S i))
    unfold turn at t
    unfold Blue at k
    split_ifs at t <;> omega
  · rw [show j = high ⟨_,h⟩ from rfl,u] at t
    have v := (lawAtEnd (P ⟨_,h⟩)).colour (S i)
    unfold turn at t
    unfold Red at v
    unfold Blue at k
    split_ifs at t <;> omega
  · let z : G := ⟨(j.val - 5) / 2,by omega⟩
    have eq : j = low z := by apply Fin.ext; simp only [low,z]; omega
    rw [eq] at t
    have v := (lo z).colour (S i)
    unfold turn at t
    unfold Red at v
    unfold Blue at k
    split_ifs at t <;> omega
  · apply t
    rw [show i = high ⟨_,h⟩ from rfl,show j = high ⟨_,g⟩ from rfl,u,u,lawLabel]
    exact hitPattern k r ⟨i.val,h⟩ ⟨j.val,g⟩
  · apply t
    rw [show i = high 0 from Fin.ext h,show j = high 1 from Fin.ext g,u,u,lawLabel,r.first]
    rfl

private theorem companion (S : I → Ultrafilter X)
    (mix : ∀ t, PairSamples.Mixed M (S (high (src t))) (S (low t)) (S (mid t)) b (sign t))
    (t : G) (d : Fin 3) :
    Joint M (S (start t d)) (S (stop t d)) (turn b (leg t d)) := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl
  · change Joint M (S (high (src t))) (S (low t)) (turn b (sign t))
    rw [red (show Red (sign t) by unfold Red sign; split <;> simp)]
    exact (mix t).hl
  · exact (mix t).hw
  exact (mix t).wl

private theorem excludeRing (k : Blue b) {P : V → Node M b} (r : Ring P) : False := by
  classical
  have one (t : G) := PairSamples.mixed (M := M) (law (P (src t))) k
    (show Red (sign t) by unfold Red sign; split <;> simp)
  choose L W h using one
  obtain ⟨S,u,l,w⟩ := assembled P L W
  have hi (v) : AtEnd M b (S (high v)) := by rw [u]; exact lawAtEnd _
  have mix (t) : PairSamples.Mixed M (S (high (src t))) (S (low t)) (S (mid t)) b (sign t) := by
    rw [u,l,w]
    exact h t
  have f (i) : Escapes (S i) := by
    by_cases a : i.val < 5
    · exact (hi ⟨_,a⟩).escapes k
    let z : G := ⟨(i.val - 5) / 2,by omega⟩
    by_cases e : i.val % 2 = 1
    · rw [show i = low z by apply Fin.ext; simp only [low,z]; omega]
      exact (mix z).lo.escapes (br k)
    rw [show i = mid z by apply Fin.ext; simp only [mid,z]; omega]
    exact (mix z).escapes k (hi _)
  have lt (i j) := (rangeFirst (f j) M (S i)).2
  have legLt (t d) : turn b (leg t d) < 5 := by
    unfold turn leg sign
    unfold Blue at k
    split_ifs <;> omega
  refine impossible ⟨fun i j ↦ turn b (first M (S i) (S j)),?_,
    allowed k r S u (fun t ↦ (mix t).lo) f,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    have := rangeFirst (f j) M (S i)
    unfold turn
    unfold Blue at k
    split_ifs <;> omega
  · intro i e
    rw [u,u,u,lawLabel,lawLabel] at e
    exact r.apart i ((back k _).symm.trans ((congrArg (turn b) e).trans (back k _)))
  · intro i j z
    exact preserves k (lt i j) (lt j z) (lt i z) (triangle M _ _ _)
  · intro t d i
    have v := preserves k (legLt t d) (lt _ i) (lt _ i) ((companion S mix t d).after (S i))
    rwa [back k] at v
  · intro t d i
    have v := preserves k (lt i _) (legLt t d) (lt i _) ((companion S mix t d).before (S i))
    rwa [back k] at v
  · intro i j t a e
    have y := red a b
    rw [back k] at y
    have z := congrArg (turn b) e
    rw [back k,back k] at z
    have q := aboveFirst k ((mix t).bounds k (hi _)).1 (hi j) (y.symm ▸ a) z
    rw [q]
    rcases k with rfl|rfl <;> rfl
  intro s t e
  have z := congrArg (turn b) e
  rw [back k,red (show Red (sign s) by unfold Red sign; split <;> simp)] at z
  rw [(mix s).below _ ((mix t).bounds k (hi _)).2 z]
  rcases k with rfl|rfl <;> rfl

/-- Three pairwise contacts are forced at each blue end. Each pair
can use its own sampling order or shared index. -/
theorem threeContacts [Nonempty X] (k : Blue b) : Three M b := by
  by_contra no
  obtain ⟨_,r⟩ := ringOfNoThree k no
  exact excludeRing k r

end
end RACatalog.S0N2.RA79.Pentagon
