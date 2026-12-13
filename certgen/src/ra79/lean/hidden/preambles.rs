pub(super) const EXCLUDE: &str =
    "theorem hiddenExclude {X : Type*} {M : code.Rep X} (mismatch : MismatchRule M)
    {b d : ℕ} {p0 p1 p2 p3 p5 p4 p6 : Ultrafilter X}
    (k : Blue b) (r : Red d) (hidden : HiddenPair M p0 p1 p2 b d)
    (left : Separates M p0 p3 p4 b) (right : Separates M p5 p1 p6 b)
    (ha : first M p0 p3 = d) (ah : first M p3 p0 = d)
    (bl : first M p5 p1 = 3 - d) (lb : first M p1 p5 = 3 - d)
    (wh : first M p2 p0 = d) (wl : first M p2 p1 = 3 - d)
    (ls : first M p1 p4 = 3 - d) : False := by
  classical
  have h0 := hidden.hi
  have h1 := hidden.lo
  have h3 := left.lo
  have h5 := right.hi
  have a2 := hidden.arch
  have a4 := left.arch k
  have a6 := right.arch k
  rw [ha] at a4
  rw [bl] at a6
  obtain ⟨p7,p8,v7⟩ := conditional (M := M) p0 k (rr r)
  obtain ⟨p9,p10,v9⟩ := conditional (M := M) p1 (br k) r
  obtain ⟨p11,p12,v11⟩ := conditional (M := M) p3 (br k) (rr r)
  have c7 := v7.mixed
  have c9 := v9.mixed
  have c11 := v11.mixed
  have a8 := c7.arch h0
  have a10 := c9.backArch k r h1
  have a12 := c11.backArch k (rr r) h3
  have h7 := c7.lo
  have h9 := a10.hi
  have h11 := a12.hi
  have m7 := mismatch k (rr r) h0 v7
  have m9 := mismatch (br k) r h1 v9
  have m11 := mismatch (br k) (rr r) h3 v11
  rw [rd r] at m7 m11
";

pub(super) const PARTNERS_ZERO: &str =
    "theorem hiddenPartners₀ {X : Type*} {M : code.Rep X} : HiddenPartners M := by
  classical
  intro b d p0 p1 p2 p3 p4 p5 p6 k r hidden left right
  by_contra no
  have deny : first M p3 p0 = d → first M p4 p1 = 3 - d →
      first M p3 p2 = b → first M p4 p2 = 7 - b → False :=
    fun a c e f ↦ no ⟨a,c,e,f⟩
";

pub(super) const PARTNERS_ONE: &str = "theorem hiddenPartners₁ {X : Type*} {M : code.Rep X}
    (tests : PartnerTests M) (sep : ReciprocalSeparation M)
    (prev : HiddenPartners M) (opposite : OppositeSign M)
    {b d : ℕ} {p0 p1 p2 p3 p4 p5 p6 : Ultrafilter X}
    (k : Blue b) (r : Red d) (hidden : HiddenPair M p0 p1 p2 b d)
    (left : Separates M p0 p3 p5 b) (right : Separates M p4 p1 p6 b) :
    first M p0 p3 = d ∧ first M p1 p4 = 3 - d ∧ first M p2 p0 = d ∧
    first M p2 p1 = 3 - d ∧ first M p1 p5 = 3 - d := by
  classical
  by_contra no
  have deny : first M p0 p3 = d → first M p1 p4 = 3 - d → first M p2 p0 = d →
      first M p2 p1 = 3 - d → first M p1 p5 = 3 - d → first M p0 p6 = d → False :=
    fun a c e f g _ ↦ no ⟨a,c,e,f,g⟩
";

pub(super) const PARTNERS: &str = "  have h0 := hidden.hi
  have h1 := hidden.lo
  have h3 := left.lo
  have h4 := right.hi
  have a2 := hidden.arch
  have a5 := left.arch k
  have a6 := right.arch k
";

pub(super) const DOUBLE: &str = "theorem doubleMissConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    (k : Blue b) (r : Red d) {p0 p1 p2 p3 p4 : Ultrafilter X}
    (h0 : AtEnd M b p0)
    (v1 : Conditional M p0 p1 p2 b d) (v3 : Conditional M p0 p3 p4 b (3 - d))
    (u0 : first M p0 p1 = 7 - b) (u1 : first M p1 p0 = b)
    (u2 : first M p0 p3 = 7 - b) (u3 : first M p3 p0 = b) : False := by
  classical
  have c1 := v1.mixed
  have c3 := v3.mixed
  have h1 := c1.lo
  have h3 := c3.lo
  have a2 := c1.arch h0
  have a4 := c3.arch h0
  have hidden := hiddenOfPath k r h0 h1 v1.path u0 u1
";

pub(super) const FORCED: &str = "theorem OneWay.forced {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p3 p4 p8 p9 p5 p7 p6 : Ultrafilter X}
    (k : Blue b) (r : Red d) (o : OneWay M p0 p1 b d)
    (f8 : Escapes p8) (path : JointPath M p0 p1 p8 (7 - b) d)
    (s7 : Separates M p0 p9 p7 b) (s6 : Separates M p5 p1 p6 b)
    (v3 : Conditional M p0 p3 p4 b (3 - d)) (miss : first M p0 p3 = 7 - b) :
    False := by
  classical
  have h9 := s7.lo
  have h3 := v3.mixed.lo
";

pub(super) const NEGATIVE: &str = "theorem OneWay.negative {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p3 p4 p8 p5 p6 p7 p13 p14 : Ultrafilter X}
    (k : Blue b) (r : Red d) (o : OneWay M p0 p1 b d)
    (f8 : Escapes p8) (path : JointPath M p0 p1 p8 (7 - b) d)
    (v3 : Conditional M p0 p3 p4 b (3 - d)) (s6 : Separates M p5 p1 p6 b)
    (s7 : Separates M p0 p3 p7 b) (v13 : Conditional M p1 p13 p14 (7 - b) (3 - d))
    (det : Red (first M p1 p13) ∨ Red (first M p13 p1)) :
    first M p0 p3 = 3 - d ∧ first M p3 p0 = d := by
  classical
  by_contra denied
  have fail : first M p3 p0 = d → first M p0 p3 = 3 - d → False :=
    fun nh hn ↦ denied ⟨hn,nh⟩
  have hit : first M p1 p13 = b → first M p13 p1 = 7 - b → False := by
    intro lj jl
    rcases det with e|e
    · exact rb e k lj
    exact rb e (br k) jl
  have h3 := s7.lo
";

pub(super) const POSITIVE: &str = "theorem OneWay.positive {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p3 p8 p5 p6 p7 : Ultrafilter X}
    (k : Blue b) (r : Red d) (o : OneWay M p0 p1 b d)
    (f8 : Escapes p8) (path : JointPath M p0 p1 p8 (7 - b) d)
    (s6 : Separates M p5 p1 p6 b) (s7 : Separates M p0 p3 p7 b)
    (hn : first M p0 p3 = 3 - d) (nh : first M p3 p0 = d) : False := by
  classical
  have h3 := s7.lo
  obtain ⟨p4,v3,fix3⟩ := orderedRetained k (rr r) h3 hn
";

pub(super) const ONE_WAY: &str = "  have h0 := o.hi
  have h1 := o.lo
  have h5 := s6.hi
  obtain ⟨p2,v1,fix1⟩ := orderedRetained k r h1 o.forward
  have c1 := v1.mixed
  have c3 := v3.mixed
  have a2 := c1.arch h0
  have a4 := c3.arch h0
";
