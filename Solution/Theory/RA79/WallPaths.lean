/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.DeletionBound
public import Solution.Theory.RA79.Aligned

/-!
# Short paths after deleting a wall in 79₈₃

In the reachability relation used for block deletion, a wall is particularly
easy to avoid. One choice of four intermediate points works simultaneously
for all ordered pairs in a finite test. All four avoid the wall and the test.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} {M : code.Rep X}

theorem OutsideWalk.path {A : X → Prop} {b n : ℕ} {x y : X} (w : OutsideWalk M A b x n y) :
    OutsidePath M A b x y := by
  induction w with
  | nil => exact .refl
  | snoc _ u v p ih => exact Relation.ReflTransGen.tail ih ⟨u,v,p⟩

theorem OutsideWalk.back {A : X → Prop} {n : ℕ} {x y : X} (w : OutsideWalk M A 4 x n y) :
    OutsideWalk M A 3 y n x := by
  induction w with
  | nil => exact .nil
  | snoc _ u v p ih => exact ih.cons v u (p.imp (reverseRed M) (flip M (.inr rfl)))

namespace Partition

variable (P : Partition M)

/-- Only finitely many points have some signed neighbourhood covered by
the wall together with the test. -/
private theorem exceptions (F : Finset X) :
    ∃ E : Finset X, ∀ x ∉ E, ∀ d, Red d → ∃ y ∉ F, ¬ P.W y ∧ M.L x y = d := by
  classical
  let A (x : X) := ∃ d, Red d ∧ ∀ y, M.L x y = d → y ∈ F ∨ P.W y
  have s := finiteSide M (A := A) F (fun _ h ↦ h) P.wall
  refine ⟨s.toFinset,fun x m d rd ↦ ?_⟩
  by_contra! n
  exact m (s.mem_toFinset.mpr ⟨d,rd,fun y e ↦ or_iff_not_imp_left.mpr fun out ↦
    by_contra fun o ↦ n y out o e⟩)

/-- Travel from any tested point to h, cross in red to u, move from
u to v along a forward blue or red edge (or stay put), cross in red
to l, and then go to any tested point. -/
theorem bridge [Nonempty X] (F : Finset X) :
    ∃ h u v l, (¬ P.W h ∧ h ∉ F) ∧ (¬ P.W u ∧ u ∉ F) ∧
      (¬ P.W v ∧ v ∉ F) ∧ (¬ P.W l ∧ l ∉ F) ∧
      (∀ x ∈ F, Red (M.L x h) ∨ M.L x h = 3) ∧ Red (M.L h u) ∧
      (u = v ∨ Red (M.L u v) ∨ M.L u v = 3) ∧ Red (M.L v l) ∧
      (∀ y ∈ F, Red (M.L l y) ∨ M.L l y = 3) := by
  classical
  obtain ⟨E,bound⟩ := P.exceptions F
  obtain ⟨x,_,wx,_,_⟩ := separator M P.cover P.low P.high P.cut
  obtain ⟨d,rd,miss⟩ := P.wall x wx
  obtain ⟨l,h,xl,xh,_,lo,hi,s⟩ :=
    simultaneous (fun _ : Unit ↦ P) (F ∪ E) rd (fun _ ↦ miss)
  have hf : h ∉ F ∪ E := by
    intro m
    have e := hi h m
    rw [M.L_self] at e
    unfold Red at e
    omega
  have lf : l ∉ F ∪ E := by
    intro m
    have e := lo l m
    rw [M.L_self] at e
    unfold Red at e
    omega
  simp only [Finset.mem_union,not_or] at hf lf
  obtain ⟨ll,hh⟩ := s ()
  obtain ⟨a,ra,nh⟩ := P.high h hh
  obtain ⟨c,rc,nl⟩ := P.low l ll
  obtain ⟨u,uf,uw,hu⟩ := bound h hf.2 a ra
  obtain ⟨v,vf,vw,lv⟩ := bound l lf.2 c rc
  have lu := (P.cover u).resolve_right fun e ↦ nh u (e.resolve_right uw) hu
  have hv := ((P.cover v).resolve_left (fun t ↦ nl v t lv)).resolve_right vw
  refine ⟨h,u,v,l,⟨fun w ↦ miss h w xh,hf.1⟩,⟨uw,uf⟩,⟨vw,vf⟩,
    ⟨fun w ↦ miss l w xl,lf.1⟩,fun t m ↦ hi t (Finset.mem_union_left _ m),
    hu.symm ▸ ra,?_,reverseRed M (lv.symm ▸ rc),?_⟩
  · have n : M.L u v ≠ 4 := fun e ↦ P.cut v u hv lu (flip M (.inr rfl) e)
    have k : M.L u v < 5 := M.lt _ _
    rw [← M.eq_zero_iff]
    unfold Red
    omega
  intro t m
  exact (lo t (Finset.mem_union_left _ m)).imp (reverseRed M) (flip M (.inr rfl))

/-- Every deletion contained in a wall up to finitely many exceptions
leaves a single strong component. -/
theorem wallBound {A : X → Prop} (small : Set.Finite {x | A x ∧ ¬ P.W x})
    {x y : X} (ox : ¬ A x) (oy : ¬ A y) :
      ∃ n ≤ 5, OutsideWalk M A 3 x n y := by
  classical
  have : Nonempty X := ⟨x⟩
  let F := insert x (insert y small.toFinset)
  obtain ⟨h,u,v,l,hf,uf,vf,lf,hi,hu,uv,vl,lo⟩ := P.bridge F
  have out {z} (o : ¬ P.W z ∧ z ∉ F) : ¬ A z := fun az ↦
    o.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (small.mem_toFinset.mpr ⟨az,o.1⟩)))
  have start : OutsideWalk M A 3 x 2 u :=
    .snoc (.snoc .nil ox (out hf) (hi x (by simp [F]))) (out hf) (out uf) (.inl hu)
  have finish {n} (p : OutsideWalk M A 3 x n v) : OutsideWalk M A 3 x (n+2) y :=
    .snoc (.snoc p (out vf) (out lf) (.inl vl)) (out lf) oy (lo y (by simp [F]))
  rcases uv with e|step
  · exact ⟨4,by decide,finish (e ▸ start)⟩
  exact ⟨5,by decide,finish (.snoc start (out uf) (out vf) step)⟩

theorem connected {A : X → Prop} (small : Set.Finite {x | A x ∧ ¬ P.W x})
    {x y : X} (ox : ¬ A x) (oy : ¬ A y) : OutsidePath M A 3 x y := by
  obtain ⟨_,_,walk⟩ := P.wallBound small ox oy
  exact walk.path

/-- Outside either side, three steps suffice. Use direction 3 for
deleting the lower side and direction 4 for deleting the upper side. -/
theorem sideBridge {b : ℕ} (blue : b = 3 ∨ b = 4) (F : Finset X) (x y : X) :
    let S := if b = 3 then P.L else P.H
    ∃ q t, ¬ S q ∧ q ∉ F ∧ ¬ S t ∧ t ∉ F ∧ (Red (M.L x q) ∨ M.L x q = b) ∧
      M.L q t = b ∧ Red (M.L t y) := by
  classical
  have : Nonempty X := ⟨x⟩
  obtain ⟨p,_,wp,_,_⟩ := separator M P.cover P.low P.high P.cut
  obtain ⟨d,rd,miss⟩ := P.wall p wp
  obtain ⟨E,test⟩ := P.control rd miss
  let G := insert x (insert y (F ∪ E))
  obtain ⟨q,pq,high⟩ := extreme M rd blue p G
  have nq : q ∉ G := by
    intro m
    have e := high q m
    rw [M.L_self] at e
    unfold Red at e
    omega
  have ne : y ≠ q := by rintro rfl; exact nq (by simp [G])
  obtain ⟨t,yt,qt⟩ := bracket M (.inl rfl) blue ne
  have nt : t ∉ G := by
    intro m
    have e := high t m
    rw [flip M blue qt] at e
    unfold Red at e
    omega
  have sub : F ⊆ G := fun _ m ↦ by simp [G,m]
  have keep : E ⊆ G := fun _ m ↦ by simp [G,m]
  have sides : (if b = 3 then ¬ P.L q ∧ ¬ P.L t else ¬ P.H q ∧ ¬ P.H t) := by
    rcases blue with rfl|rfl
    · obtain ⟨hq,n,_⟩ := (test q pq).2 (fun _ m ↦ high _ (keep m))
      exact ⟨n,fun l ↦ P.cut q t hq l qt⟩
    · obtain ⟨lq,n,_⟩ := (test q pq).1 (fun _ m ↦ high _ (keep m))
      exact ⟨n,fun h ↦ P.cut t q h lq (flip M (.inr rfl) qt)⟩
  refine ⟨q,t,?_,fun m ↦ nq (sub m),?_,fun m ↦ nt (sub m),
    high x (by simp [G]),qt,reverseRed M (.inl yt)⟩ <;>
    split_ifs at sides ⊢ <;> tauto

theorem sideBound {A : X → Prop}
    (small : Set.Finite {x | A x ∧ ¬ P.L x} ∨ Set.Finite {x | A x ∧ ¬ P.H x})
    {x y : X} (ox : ¬ A x) (oy : ¬ A y) : OutsideWalk M A 3 x 3 y := by
  classical
  have go (b) (blue : b = 3 ∨ b = 4) (s : Set.Finite {x | A x ∧ ¬ (if b = 3 then P.L else P.H) x})
      {u v} (ou : ¬ A u) (ov : ¬ A v) : OutsideWalk M A b u 3 v := by
    obtain ⟨q,t,nq,fq,nt,ft,uq,qt,tv⟩ := P.sideBridge blue s.toFinset u v
    have aq : ¬ A q := fun a ↦ fq (s.mem_toFinset.mpr ⟨a,nq⟩)
    have at' : ¬ A t := fun a ↦ ft (s.mem_toFinset.mpr ⟨a,nt⟩)
    exact .snoc (.snoc (.snoc .nil ou aq uq) aq at' (.inr qt)) at' ov (.inl tv)
  rcases small with l|h
  · exact go 3 (.inl rfl) l ox oy
  exact (go 4 (.inr rfl) h oy ox).back

theorem sideConnected {A : X → Prop}
    (small : Set.Finite {x | A x ∧ ¬ P.L x} ∨ Set.Finite {x | A x ∧ ¬ P.H x})
    {x y : X} (ox : ¬ A x) (oy : ¬ A y) : OutsidePath M A 3 x y := by
  exact (P.sideBound small ox oy).path

/-- Every set that disconnects the network has infinitely many points
outside each of the three blocks of every separated cover. -/
theorem deletionObstruction {A : X → Prop} {x y : X} (ox : ¬ A x) (oy : ¬ A y)
    (fail : ¬ OutsidePath M A 3 x y) (P : Partition M) :
    Set.Infinite {x | A x ∧ ¬ P.L x} ∧ Set.Infinite {x | A x ∧ ¬ P.H x} ∧
      Set.Infinite {x | A x ∧ ¬ P.W x} :=
  ⟨fun f ↦ fail (P.sideConnected (.inl f) ox oy),
    fun f ↦ fail (P.sideConnected (.inr f) ox oy),fun f ↦ fail (P.connected f ox oy)⟩

end Partition

end RACatalog.S0N2.RA79
