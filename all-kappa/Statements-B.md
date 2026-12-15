# 階段 B 的定義與定理敘述

分裂圖用兩組自然數標號表示，頂點用互不相交的標籤。none 是 z。Legal 的排列條件同時表達無重複與覆蓋。P 為零或一個區塊的串列，F 僅列外部區塊。counts 用 tally 0、1、2 分別表示 q、2n、t。

本階段共 37 條定理，含 private 輔助引理。

以下依原始碼順序保留共同變數、定義與所有定理的前提和結論，省略證明項。共同命名空間為 Split199。

## [B.lean](Lean/B.lean)

~~~lean
structure SplitGraph where
  K : Finset ℕ
  I : Finset ℕ
  edge : ℕ → ℕ → Bool -- point, clique
~~~

~~~lean
abbrev CVertex := Option ℕ
~~~

~~~lean
abbrev Vertex := Sum CVertex ℕ
~~~

~~~lean
def cl (u : CVertex) : Vertex := .inl u
~~~

~~~lean
def pt (y : ℕ) : Vertex := .inr y
~~~

~~~lean
def z := cl none
~~~

~~~lean
def SplitGraph.N (G : SplitGraph) (y : ℕ) := G.K.filter (fun u => G.edge y u)
~~~

~~~lean
def SplitGraph.R (G : SplitGraph) (u : ℕ) := G.I.filter (fun y => G.edge y u)
~~~

~~~lean
def ClassS (G : SplitGraph) (c : ℤ) : Prop :=
  1 ≤ c ∧ G.K.Nonempty ∧
  (∀ y ∈ G.I, c ≤ ((G.N y).card : ℤ)) ∧
  (∀ u ∈ G.K, ((G.R u).card : ℤ) ≤ c+1) ∧
  ∀ u ∈ G.K, ∀ v ∈ G.K,
    (((G.R u \ G.R v) ∪ (G.R v \ G.R u)).card : ℤ) ≤ c
~~~

~~~lean
def Sees (G : SplitGraph) (y : ℕ) : CVertex → Prop
  | none => True
  | some u => G.edge y u = true
~~~

~~~lean
def Link (G : SplitGraph) : Vertex → Vertex → Prop
  | .inl _, .inl _ => True
  | .inl u, .inr y | .inr y, .inl u => Sees G y u
  | .inr _, .inr _ => False
~~~

~~~lean
noncomputable def ground (G : SplitGraph) : List Vertex :=
  G.K.toList.map (fun u => cl (some u)) ++ G.I.toList.map pt
~~~

~~~lean
def Traceable (G : SplitGraph) : Prop :=
  ∃ l, Perm l (ground G) ∧ IsChain (Link G) l
~~~

~~~lean
structure Block where
  a : CVertex
  b : CVertex
  vs : List Vertex
~~~

~~~lean
def tip (u : CVertex) : Block := ⟨u,u,[cl u]⟩
~~~

~~~lean
def cat (L : Block) (y : ℕ) (R : Block) : Block :=
  ⟨L.a,R.b,L.vs ++ pt y :: R.vs⟩
~~~

~~~lean
def flipB (B : Block) : Block := ⟨B.b,B.a,B.vs.reverse⟩
~~~

~~~lean
inductive Alt (G : SplitGraph) : Block → Prop
  | one (u) : Alt G (tip u)
  | join {L R y} : Alt G L → Alt G R → Sees G y L.b → Sees G y R.a → Alt G (cat L y R)
~~~

~~~lean
variable {G : SplitGraph} {x y : ℕ} {L R D : Block} {F H : List Block}
~~~

### [Alt.flip](Lean/B.lean#L66)

~~~lean
theorem Alt.flip (b : Alt G L) : Alt G (flipB L)
~~~

### [Alt.ends](Lean/B.lean#L75)

~~~lean
theorem Alt.ends (b : Alt G L) :
    L.vs.head? = some (cl L.a) ∧ L.vs.getLast? = some (cl L.b)
~~~

### [Alt.chain](Lean/B.lean#L87)

~~~lean
theorem Alt.chain (b : Alt G L) : IsChain (Link G) L.vs
~~~

~~~lean
def flat (F : List Block) := F.flatMap Block.vs
~~~

~~~lean
def Legal (G : SplitGraph) (x : ℕ) (F : List Block) : Prop :=
  (∀ B ∈ F, Alt G B) ∧ Perm (pt x :: flat F) (z :: ground G)
~~~

~~~lean
inductive Step (G : SplitGraph) : List Block → List Block → Prop
  | reorder {F H : List Block} (e : Perm F H) : Step G F H
  | reverse {L : Block} {F : List Block} : Step G (L :: F) (flipB L :: F)
  | other {L R : Block} {y : ℕ} {D : Block} {F : List Block} (l : Alt G L) (r : Alt G R) (edge : Sees G y D.b) :
      Step G (cat L y R :: D :: F) (L :: cat D y R :: F)
  | same {L R : Block} {y : ℕ} {F : List Block} (l : Alt G L) (r : Alt G R) (edge : Sees G y L.a) (proper : L.a ≠ L.b) :
      Step G (cat L y R :: F) (cat (flipB L) y R :: F)
~~~

### [Alt.cut](Lean/B.lean#L109)

~~~lean
theorem Alt.cut (l : Alt G (cat L y R)) (hL : Alt G L) (hR : Alt G R) :
    Sees G y L.b ∧ Sees G y R.a
~~~

### [Step.preserves](Lean/B.lean#L120)

~~~lean
theorem Step.preserves (s : Step G F H) (old : Legal G x F) : Legal G x H
~~~

~~~lean
inductive Orbit (G : SplitGraph) (F : List Block) : List Block → Prop
  | base : Orbit G F F
  | move {U V} : Orbit G F U → Step G U V → Orbit G F V
~~~

### [Orbit.preserves](Lean/B.lean#L149)

~~~lean
theorem Orbit.preserves (s : Orbit G F H) (old : Legal G x F) : Legal G x H
~~~

### [stitch](Lean/B.lean#L154)

~~~lean
private theorem stitch (l : Alt G L) (r : Alt G R) (good : ∀ B ∈ F, Alt G B) :
    IsChain (Link G) (L.vs ++ (flat F ++ R.vs)) ∧
    (L.vs ++ (flat F ++ R.vs)).head? = some (cl L.a) ∧
    (L.vs ++ (flat F ++ R.vs)).getLast? = some (cl R.b)
~~~

### [two_blocks](Lean/B.lean#L174)

~~~lean
theorem two_blocks (old : Legal G x (L :: R :: F))
    (a : Sees G x L.a) (b : Sees G x R.b) : Traceable G
~~~

~~~lean
variable {P T : List Block} {u : CVertex}
~~~

### [Step.attach](Lean/B.lean#L209)

~~~lean
theorem Step.attach (s : Step G F H) (P : List Block) : Step G (F ++ P) (H ++ P)
~~~

### [Orbit.attach](Lean/B.lean#L216)

~~~lean
theorem Orbit.attach (s : Orbit G F H) (P : List Block) : Orbit G (F ++ P) (H ++ P)
~~~

~~~lean
def Outside (G : SplitGraph) (F : List Block) (v : CVertex) : Prop :=
  ∃ D T, Orbit G F (D :: T) ∧ D.b = v
~~~

~~~lean
def Protected (G : SplitGraph) (x : ℕ) (P : List Block) : Prop :=
  (P = [] ∧ ∀ D T, Legal G x (D :: T) → ¬ Sees G x D.b) ∨
  (∃ D, P = [D] ∧ Sees G x D.b ∧
    ∀ E T, Legal G x (E :: T) → Sees G x E.b → D.vs.length ≤ E.vs.length)
~~~

### [outside_disjoint](Lean/B.lean#L229)

~~~lean
theorem outside_disjoint (nt : ¬ Traceable G) (old : Legal G x (F ++ P))
    (protect : Protected G x P) (out : Outside G F u) : ¬ Sees G x u
~~~

~~~lean
def EndOf (D : Block) (v : CVertex) := D.a = v ∨ D.b = v
~~~

### [cap_property](Lean/B.lean#L242)

~~~lean
theorem cap_property (o : Orbit G F (cat L y R :: T))
    (l : Alt G L) (r : Alt G R) (fixed : ¬ Outside G F L.b)
    (endpt : ∃ D ∈ cat L y R :: T, EndOf D u) (see : Sees G y u) :
    u = R.b
~~~

## [Counts.lean](Lean/Counts.lean)

~~~lean
variable {G : SplitGraph} {x y : ℕ} {L R D : Block} {F H P T : List Block} {u : CVertex}
~~~

### [Alt.split](Lean/Counts.lean#L10)

~~~lean
theorem Alt.split (h : Alt G D) (mem : pt y ∈ D.vs) :
    ∃ L R, D = cat L y R ∧ Alt G L ∧ Alt G R
~~~

### [Legal.nd](Lean/Counts.lean#L24)

~~~lean
theorem Legal.nd (h : Legal G x F) : (flat F).Nodup
~~~

### [Orbit.front](Lean/Counts.lean#L38)

~~~lean
theorem Orbit.front (o : Orbit G F H) (d : D ∈ H) :
    ∃ T, Orbit G F (D::T) ∧ Perm H (D::T)
~~~

~~~lean
def OutFree (G : SplitGraph) (F : List Block) (y : ℕ) :=
  ∀ v, Outside G F v → ¬ Sees G y v
~~~

### [protected_points](Lean/Counts.lean#L46)

~~~lean
theorem protected_points (old : Legal G x (F ++ P)) (pr : Protected G x P)
    (d : D ∈ P) (m : pt y ∈ D.vs) : OutFree G F y
~~~

~~~lean
noncomputable def mark (G : SplitGraph) (F : List Block) (v : CVertex) : ℤ := by
  classical
  exact if Outside G F v then 1 else 0
~~~

~~~lean
def pair (y : ℕ) (w : CVertex → ℤ) : Vertex → Vertex → ℤ
  | .inl v, .inr i | .inr i, .inl v => if i=y then w v else 0
  | _, _ => 0
~~~

~~~lean
def cost (f : Vertex → Vertex → ℤ) : List Vertex → ℤ
  | [] => 0
  | [_] => 0
  | a::b::l => f a b + cost f (b::l)
~~~

### [cost_add](Lean/Counts.lean#L88)

~~~lean
theorem cost_add {f : Vertex → Vertex → ℤ} {l r : List Vertex} {u v}
    (a : l.getLast? = some u) (b : r.head? = some v) :
    cost f (l ++ r) = cost f l + f u v + cost f r
~~~

~~~lean
def weight (y : ℕ) (w : CVertex → ℤ) (B : Block) := cost (pair y w) B.vs
~~~

~~~lean
def mass (y : ℕ) (w : CVertex → ℤ) (F : List Block) := (F.map (weight y w)).sum
~~~

### [weight_cat](Lean/Counts.lean#L113)

~~~lean
theorem weight_cat {i : ℕ} {w : CVertex → ℤ} (l : Alt G L) (r : Alt G R) :
    weight y w (cat L i R) = weight y w L + weight y w R +
      (if i = y then w L.b + w R.a else 0)
~~~

### [weight_flip](Lean/Counts.lean#L124)

~~~lean
theorem weight_flip {w : CVertex → ℤ} (l : Alt G L) :
    weight y w (flipB L) = weight y w L
~~~

### [mark_of_end](Lean/Counts.lean#L133)

~~~lean
theorem mark_of_end (o : Orbit G F (D::T)) :
    mark G F D.a = 1 ∧ mark G F D.b = 1
~~~

### [Orbit.mass_eq](Lean/Counts.lean#L138)

~~~lean
theorem Orbit.mass_eq (o : Orbit G F H) (old : Legal G x (F ++ P)) (y : ℕ) :
    mass y (mark G F) H = mass y (mark G F) F
~~~

### [weight_absent](Lean/Counts.lean#L163)

~~~lean
theorem weight_absent {w : CVertex → ℤ} (g : Alt G L) (abs : pt y ∉ L.vs) :
    weight y w L = 0
~~~

### [mass_absent](Lean/Counts.lean#L173)

~~~lean
theorem mass_absent {w : CVertex → ℤ} (g : ∀ B ∈ F, Alt G B)
    (abs : pt y ∉ flat F) : mass y w F = 0
~~~

### [mass_cut](Lean/Counts.lean#L183)

~~~lean
theorem mass_cut {w : CVertex → ℤ} (l : Alt G L) (r : Alt G R)
    (g : ∀ B ∈ T, Alt G B)
    (nd : (flat (cat L y R::T)).Nodup) :
    mass y w (cat L y R :: T) = w L.b+w R.a
~~~

### [Orbit.slot](Lean/Counts.lean#L196)

~~~lean
theorem Orbit.slot (o : Orbit G F (cat L y R::T)) (old : Legal G x (F++P))
    (l : Alt G L) (r : Alt G R) :
    mass y (mark G F) F = mark G F L.b + mark G F R.a
~~~

### [mass_zero_iff](Lean/Counts.lean#L208)

~~~lean
theorem mass_zero_iff (old : Legal G x (F++P)) (my : pt y ∈ flat F) :
    mass y (mark G F) F = 0 ↔ OutFree G F y
~~~

~~~lean
def charge (w : CVertex → ℤ) (d : ℕ → ℤ) : Vertex → ℤ
  | .inl u => 2*w u
  | .inr i => -(d i)
~~~

~~~lean
def score (f : Vertex → ℤ) (l : List Vertex) := (l.map f).sum
~~~

### [block_charge](Lean/Counts.lean#L260)

~~~lean
theorem block_charge {w : CVertex → ℤ} {d : ℕ → ℤ}
    (l : Alt G L) (nd : L.vs.Nodup)
    (locald : ∀ i, pt i ∈ L.vs → d i = weight i w L) :
    score (charge w d) L.vs = w L.a+w L.b
~~~

### [forest_charge](Lean/Counts.lean#L291)

~~~lean
theorem forest_charge (w : CVertex → ℤ) (g : ∀ B ∈ F, Alt G B)
    (nd : (flat F).Nodup) (d : ℕ → ℤ) (locald : ∀ i, pt i ∈ flat F → d i = mass i w F) :
    score (charge w d) (flat F) = (F.map (fun B => w B.a+w B.b)).sum
~~~

### [slot_cases](Lean/Counts.lean#L316)

~~~lean
theorem slot_cases (old : Legal G x (F ++ P)) (m : pt y ∈ flat F) :
    mass y (mark G F) F = 0 ∨ mass y (mark G F) F = 1 ∨ mass y (mark G F) F = 2
~~~

### [mark_supported](Lean/Counts.lean#L325)

~~~lean
theorem mark_supported (old : Legal G x (F ++ P)) (out : Outside G F u) :
    cl u ∈ flat F
~~~

~~~lean
noncomputable def tally (G : SplitGraph) (F : List Block) (i : ℤ) : ℤ :=
  (G.I.toList.map (fun y => if mass y (mark G F) F = i then (1:ℤ) else 0)).sum
~~~

~~~lean
noncomputable def sizeA (G : SplitGraph) (F : List Block) : ℤ :=
  (G.K.toList.map (fun u => mark G F (some u))).sum
~~~

### [sum_const](Lean/Counts.lean#L347)

~~~lean
private theorem sum_const {α : Type} (l : List α) (f : α → ℤ) (v : ℤ)
    (h : ∀ a ∈ l, f a = v) : (l.map f).sum = l.length * v
~~~

### [sum_scale](Lean/Counts.lean#L356)

~~~lean
private theorem sum_scale {α : Type} (l : List α) (f : α → ℤ) (v : ℤ) :
    (l.map (fun i => v*f i)).sum = v*(l.map f).sum
~~~

### [balance](Lean/Counts.lean#L362)

~~~lean
theorem balance (old : Legal G x F) (w : CVertex → ℤ) (d : ℕ → ℤ)
    (locald : ∀ i, pt i ∈ flat F → d i = mass i w F) :
    -d x + (F.map (fun B => w B.a+w B.b)).sum =
    2*w none + (2*(G.K.toList.map (fun u => w (some u))).sum -
      (G.I.toList.map d).sum)
~~~

### [number_blocks](Lean/Counts.lean#L377)

~~~lean
theorem number_blocks (old : Legal G x F) :
    (F.length : ℤ) = (G.K.card : ℤ)-G.I.card+2
~~~

### [outside_degree](Lean/Counts.lean#L394)

~~~lean
theorem outside_degree (old : Legal G x (F ++ P)) (pr : Protected G x P) (nt : ¬ Traceable G) :
    (G.I.toList.map (fun y => mass y (mark G F) F)).sum =
    2*sizeA G F - 2*F.length
~~~

### [outside_zero_iff](Lean/Counts.lean#L464)

~~~lean
theorem outside_zero_iff (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ Traceable G) (yi : y ∈ G.I) :
    mass y (mark G F) F = 0 ↔ OutFree G F y
~~~

### [counts](Lean/Counts.lean#L481)

~~~lean
theorem counts (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ Traceable G) :
    let k : ℤ := G.K.card
    let m : ℤ := G.I.card
    let h : ℤ := P.length
    let r : ℤ := F.length
    let e := sizeA G F
    let p := k-e
    let q := tally G F 0
    let t := tally G F 2
    let n := p-q+2-h
    (∀ y ∈ G.I, mass y (mark G F) F = 0 ↔ OutFree G F y) ∧
    r = k-m+2-h ∧ tally G F 1 = 2*n ∧ m = q+2*n+t ∧ e=n+t+r
~~~
