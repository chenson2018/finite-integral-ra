/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TailForcing
public import Solution.Theory.RA79.EndReturnColumn

/-!
# A common return across several ordinary anchors

Use one return h < w < p from a late sample h of H. Whenever w < q
and q < x < h, a blue square makes x red to w. We can propagate w < q
through any number of blue steps to probes with a missing opposite tail.
In particular the probes forced red to w cannot form a directed red path.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn.ReturnWall
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {H P Q W G J K : Probe M} {p : X} {b : ℕ}

/-- The opposite red sign leads to some high probe missing H. -/
def Controlled (H Q : Probe M) (b : ℕ) : Prop :=
  Red (Q.L H) ∧ ∃ K : Probe M, Far K b ∧ Q.L K = 3 - Q.L H ∧ K.L H = b

/-- The last blue step can go to any probe missing H. Each intermediate
step must land on a controlled probe. -/
def Inside (H P G : Probe M) (b : ℕ) : Prop :=
  G.L H = b ∧ ∃ Q, Relation.ReflTransGen
    (fun A B : Probe M ↦ A.L B = b ∧ Controlled H B b) P Q ∧ Q.L G = b

theorem direct (pg : P.L G = b) (gh : G.L H = b) : Inside H P G b :=
  ⟨gh,P,.refl,pg⟩

theorem via (pq : P.L Q = b) (c : Controlled H Q b) (qg : Q.L G = b)
    (gh : G.L H = b) : Inside H P G b :=
  ⟨gh,Q,.single ⟨pq,c⟩,qg⟩

private theorem returns (k : Blue b) (hit : H.support p) :
    ∃ W : Probe M, H.Joint W b ∧ W.Joint (atPoint M p) b := by
  classical
  let w (i : Finset X) := if h : Red (M.L p (H.val i)) then
    (middle M k (reverseRed M h)).choose else p
  have t : ∀ᶠ i in U X, M.L (H.val i) (w i) = b ∧ M.L (w i) p = b := by
    apply Filter.Eventually.mono hit
    intro i e
    simp only [w,dite_eq_left e]
    exact (middle M k (reverseRed M e)).choose_spec
  exact ⟨⟨w⟩,t.mono fun _ h ↦ h.1,t.mono fun _ h ↦ h.2⟩

private theorem avoid (k : Blue b) (f : Far H b) (c : Controlled H Q b)
    (hw : H.Joint W b) (wp : W.Joint (atPoint M p) b) : ¬ Red (Q.L W) := by
  obtain ⟨r,K,g,qk,kh⟩ := c
  obtain ⟨i,u,v,t⟩ := ((colLabels Q H).and ((colLabels Q K).and (labels Q W))).exists
  have no : ¬ OppositeTail H (Q.val i) (Q.L H) b :=
    fun h ↦ rb ((coversTail_iff k (rr r)).mp h K g (v.trans qk)) k kh
  have a := (controlOfMissing k r f u no).fixed k {p}
  obtain ⟨j,e,x,y,z⟩ := (a.and (hw.and (wp.and t))).exists
  rw [← z]
  exact e _ x p (Finset.mem_singleton_self _) y

private theorem propagate (k : Blue b) (f : Far H b)
    (hw : H.Joint W b) (wp : W.Joint (atPoint M p) b)
    (pw : P.L W = 7 - b) (pq : P.L Q = b) (c : Controlled H Q b) : Q.L W = 7 - b := by
  have nr := avoid k f c hw wp
  obtain ⟨x,y,z,a,d,e⟩ := triple P Q W
  have zx := (flip M (br k) (d.trans pw)).trans (bd k)
  exact e.symm.trans (flip M k (step M k zx (a.trans pq)
    (fun t ↦ nr (e ▸ reverseRed M t))))

private theorem square (k : Blue b) (hw : H.Joint W b)
    (pw : P.L W = 7 - b) (pg : P.L G = b) (gh : G.L H = b) : Red (G.L W) := by
  obtain ⟨i,u,v⟩ := ((labels P W).and (labels P G)).exists
  obtain ⟨j,t,a,d⟩ := (v.and ((labels G H).and (labels G W))).exists
  obtain ⟨l,x,y,z,s⟩ := (u.and (a.and (d.and hw))).exists
  rw [← z]
  exact diagonal M k (y.trans gh) s ((flip M (br k) (x.trans pw)).trans (bd k)) (t.trans pg)


private theorem along (k : Blue b) (f : Far H b)
    (hw : H.Joint W b) (wp : W.Joint (atPoint M p) b)
    (pw : P.L W = 7 - b) (h : Inside H P G b) : Red (G.L W) := by
  obtain ⟨gh,Q,path,qg⟩ := h
  refine square k hw ?_ qg gh
  clear qg
  induction path with
  | refl => exact pw
  | tail _ e ih => exact propagate k f hw wp ih e.1 e.2

private theorem sample (h : Inside H P G b) :
    ∀ᶠ i in U X, Inside H (atPoint M (P.val i)) G b := by
  obtain ⟨gh,Q,path,qg⟩ := h
  rcases path.cases_head with rfl|⟨S,⟨ps,c⟩,rest⟩
  · exact (colLabels P G).mono fun _ t ↦ direct (t.trans qg) gh
  exact (colLabels P S).mono fun _ t ↦ ⟨gh,Q,rest.head ⟨t.trans ps,c⟩,qg⟩

/-- The same return works for the entire finite list, even when its
members are reached along different paths. -/
theorem common (k : Blue b) (f : Far H b) (hit : Red (P.L H))
    (S : Finset (Probe M)) (h : ∀ G ∈ S, Inside H P G b) :
    ∃ W : Probe M, H.Joint W b ∧ ∀ G ∈ S, Red (G.L W) := by
  have e := (eventually_all_finset S).mpr fun G m ↦ sample (h G m)
  obtain ⟨i,t,s⟩ := (((tests H).observes P).and e).exists
  obtain ⟨W,hw,wp⟩ := returns k (t.mpr hit)
  obtain ⟨_,u,v⟩ := (wp.and (read W (P.val i))).exists
  have pw : (atPoint M (P.val i)).L W = 7 - b := v.symm.trans (flip M k u)
  exact ⟨W,hw,fun G m ↦ along k f hw wp pw (s G m)⟩

/-- A directed red path is impossible. Its two ends may be the same probe. -/
theorem noPath (k : Blue b) (f : Far H b) (hit : Red (P.L H))
    (g : Inside H P G b) (j : Inside H P J b) (l : Inside H P K b)
    (r : Red (G.L J)) (eq : J.L K = G.L J) : False := by
  classical
  obtain ⟨W,_,t⟩ := common k f hit {G,J,K} (by
    intro A m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> assumption)
  have u := t J (by simp)
  have q := (cycle r (t G (by simp)) u).2
  have z := (cycle (eq.symm ▸ r : Red (J.L K)) u (t K (by simp))).1
  unfold Red at r
  omega

/-- A forbidden configuration involving only ordered entries at one end. -/
theorem forbidden (k : Blue b) (f : Far H b) (a : Far G b)
    (pq : P.L Q = b) (pg : P.L G = b) (qj : Q.L J = b)
    (gh : G.L H = b) (jh : J.L H = b)
    (ph : Red (P.L H)) (qh : Red (Q.L H)) (qg : Q.L G = 3 - Q.L H)
    (gj : Red (G.L J)) (jg : J.L G = G.L J) : False :=
  noPath k f ph (direct pg gh) (via pq ⟨qh,G,a,qg,gh⟩ qj jh) (direct pg gh) gj jg

end RACatalog.S0N2.RA79.EndColumn.ReturnWall
