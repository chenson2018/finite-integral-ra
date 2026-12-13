/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.NeighbourPaths

/-!
# Three colours at an extreme in 79₈₃

Fix p. If all sufficiently high blue successors of p have only finitely
many red contacts in its past, then three colours suffice on a high region.
A red edge between sparse successors makes all sufficiently high red
neighbours of p complete that edge. In this case all high regions contain
red triangles.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79
open Deletion

variable {X : Type*} (M : code.Rep X) {p x y : X} {b : ℕ}

/-- Every sufficiently high red neighbour of p completes this edge. -/
theorem SparseAcross.complete (k : Blue b) (sx : SparseAcross M p b x)
    (sy : SparseAcross M p b y) (xy : M.L x y = 1) :
    ∃ F : Finset X, ∀ h, Red (M.L p h) → Extreme M F b h →
      M.L y h = 1 ∧ M.L h x = 1 := by
  classical
  obtain ⟨F,u⟩ := SparseAcross.hit M k sx
  obtain ⟨G,v⟩ := SparseAcross.hit M k sy
  exact ⟨F ∪ G,fun h r e ↦ redTriangle M xy
    (u _ r fun _ m ↦ e _ (Finset.mem_union_left _ m))
    (v _ r fun _ m ↦ e _ (Finset.mem_union_right _ m))⟩

/-- One independent set and one block suffice for three colours. -/
private theorem colourUnion {A B P : X → Prop} (ind : Independent M A)
    (blk : Block M B) (cover : ∀ z, P z → A z ∨ B z) : ColoursOn M P 3 := by
  classical
  obtain ⟨c,h⟩ := splitBlock M blk
  let f (z) : Fin 3 := if A z then 2 else ⟨(c z).val,by omega⟩
  refine ⟨f,fun u v pu pv r eq ↦ ?_⟩
  have e := congrArg Fin.val eq
  unfold f at e
  split_ifs at e with a d d <;> simp only at e
  · exact ind _ _ a d r
  · omega
  · omega
  exact h _ _ ((cover _ pu).resolve_left a) ((cover _ pv).resolve_left d) r (Fin.ext e)

/-- A finite test beyond which every blue successor is sparse. -/
def EventuallySparse (p : X) (b : ℕ) :=
  ∃ F : Finset X, ∀ z, Extreme M F b z → M.L p z = b → SparseAcross M p b z

theorem EventuallySparse.cover (s : EventuallySparse M p b) :
    ∃ F : Finset X, ∀ z, Extreme M F b z → Red (M.L p z) ∨ SparseAcross M p b z := by
  classical
  obtain ⟨F,h⟩ := s
  exact ⟨insert p F,fun z e ↦ (e p (by simp)).imp_right
    (h z fun _ m ↦ e _ (Finset.mem_insert_of_mem m))⟩

theorem EventuallySparse.three (k : Blue b) (s : EventuallySparse M p b) :
    ∃ F : Finset X, ColoursOn M (Extreme M F b) 3 := by
  classical
  obtain ⟨F,c⟩ := EventuallySparse.cover M s
  by_cases i : Independent M (SparseAcross M p b)
  · exact ⟨F,colourUnion M i (neighbourhood M p) fun z h ↦
      (c z h).symm.imp_right (reverseRed M)⟩
  unfold Independent at i
  push Not at i
  obtain ⟨u,v,su,sv,r⟩ := i
  obtain ⟨x,y,sx,sy,xy⟩ : ∃ x y, SparseAcross M p b x ∧ SparseAcross M p b y ∧
      M.L x y = 1 := by
    rcases r with e|e
    · exact ⟨u,v,su,sv,e⟩
    exact ⟨v,u,sv,su,by rw [M.L_conv sound.lawful u v,e]; rfl⟩
  obtain ⟨G,t⟩ := SparseAcross.complete M k sx sy xy
  have a : Independent M (fun z ↦ M.L y z = 1) :=
    fun _ _ h g ↦ comparable M (.inl rfl) h g
  refine ⟨F ∪ G,colourUnion M a (sparseAcrossBlock M p k) fun z e ↦ ?_⟩
  exact (c z (fun _ m ↦ e _ (Finset.mem_union_left _ m))).imp_left
    fun r ↦ (t z r fun _ m ↦ e _ (Finset.mem_union_right _ m)).1

/-- If every high region needs at least four colours, every root
admits arbitrarily high successors with infinitely many contacts below it. -/
theorem denseSuccessors (p : X) (k : Blue b)
    (four : ∀ F : Finset X, ¬ ColoursOn M (Extreme M F b) 3) (F : Finset X) :
    ∃ x, Extreme M F b x ∧ M.L p x = b ∧
      Set.Infinite {v | M.L v p = b ∧ Red (M.L x v)} := by
  by_contra! n
  obtain ⟨G,c⟩ := EventuallySparse.three M k (p := p)
    ⟨F,fun z e h ↦ ⟨h,n z e h⟩⟩
  exact four G c

/-- Each sparse edge extends in both directions to another sparse edge,
with the two new endpoints as high as desired. All sufficiently high red
neighbours of p complete that new edge as well. -/
theorem EventuallySparse.extend (k : Blue b) (s : EventuallySparse M p b)
    (sx : SparseAcross M p b x) (sy : SparseAcross M p b y)
    (xy : M.L x y = 1) (F : Finset X) :
    ∃ u v, Extreme M F b u ∧ Extreme M F b v ∧ SparseAcross M p b u ∧
      SparseAcross M p b v ∧ M.L x v = 1 ∧ M.L u v = 1 := by
  classical
  obtain ⟨D,c⟩ := EventuallySparse.cover M s
  obtain ⟨G,t⟩ := SparseAcross.complete M k sx sy xy
  obtain ⟨v,xv,e⟩ := extreme M (.inl rfl) k x (D ∪ G ∪ F)
  have sv := (c v fun _ m ↦ e _ (by simp [m])).resolve_left (fun r ↦ by
    have h := (t v r fun _ m ↦ e _ (by simp [m])).2
    rw [M.L_conv sound.lawful x v,xv] at h
    contradiction)
  obtain ⟨H,a⟩ := SparseAcross.complete M k sx sv xv
  obtain ⟨u,vu,f⟩ := extreme M (.inr rfl) k v (D ∪ H ∪ F)
  have su := (c u fun _ m ↦ f _ (by simp [m])).resolve_left (fun r ↦ by
    have h := (a u r fun _ m ↦ f _ (by simp [m])).1
    omega)
  exact ⟨u,v,fun _ m ↦ f _ (by simp [m]),fun _ m ↦ e _ (by simp [m]),
    su,sv,xv,by rw [M.L_conv sound.lawful v u,vu]; rfl⟩

theorem EventuallySparse.triangle (k : Blue b) (s : EventuallySparse M p b)
    (sx : SparseAcross M p b x) (sy : SparseAcross M p b y)
    (xy : M.L x y = 1) (F : Finset X) :
    ∃ u v w, Extreme M F b u ∧ Extreme M F b v ∧ Extreme M F b w ∧
      M.L u v = 1 ∧ M.L v w = 1 ∧ M.L w u = 1 := by
  classical
  obtain ⟨u,v,eu,ev,su,sv,_,uv⟩ := EventuallySparse.extend M k s sx sy xy F
  obtain ⟨G,t⟩ := SparseAcross.complete M k su sv uv
  obtain ⟨w,pw,e⟩ := extreme M (.inl rfl) k p (F ∪ G)
  exact ⟨u,v,w,eu,ev,fun _ m ↦ e _ (Finset.mem_union_left _ m),uv,
    t _ (.inl pw) fun _ m ↦ e _ (Finset.mem_union_right _ m)⟩

end RACatalog.S0N2.RA79
