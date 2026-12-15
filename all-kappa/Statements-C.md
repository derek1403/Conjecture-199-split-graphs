# 階段 C 的定義與定理敘述

full 的結論為每個外部區塊的 single 值等於零。因旋轉不改變區塊總數，Optimal 最小化單點區塊數等價於最大化非平凡區塊數。Distances 處理計數，Ends 把計數的前提連回森林。所有不等式在 D 的 data_of_forest 中實例化。

本階段共 60 條定理，含 private 輔助引理。

以下依原始碼順序保留共同變數、定義與所有定理的前提和結論，省略證明項。共同命名空間為 Split199。

## [Exchange.lean](Lean/Exchange.lean)

~~~lean
variable {G : SplitGraph} {x y : ℕ} {L R D : Block} {F H P T : List Block} {u v w : CVertex}
~~~

~~~lean
def single (D : Block) : ℕ := if D.vs.length = 1 then 1 else 0
~~~

~~~lean
def singles (F : List Block) := (F.map single).sum
~~~

~~~lean
def Optimal (G : SplitGraph) (F : List Block) := ∀ H, Orbit G F H → singles F ≤ singles H
~~~

### [Orbit.transitive](Lean/Exchange.lean#L12)

~~~lean
theorem Orbit.transitive {U} (o : Orbit G F H) (s : Orbit G H U) : Orbit G F U
~~~

### [choose_optimal](Lean/Exchange.lean#L17)

~~~lean
theorem choose_optimal (G : SplitGraph) (F : List Block) :
    ∃ H, Orbit G F H ∧ Optimal G H
~~~

### [single_cat](Lean/Exchange.lean#L26)

~~~lean
theorem single_cat (L R : Block) (y : ℕ) (l : Alt G L) :
    single (cat L y R) = 0
~~~

### [single_tip](Lean/Exchange.lean#L35)

~~~lean
theorem single_tip (l : Alt G L) (h : 0 < single L) : ∃ u, L = tip u
~~~

### [forced_tip](Lean/Exchange.lean#L40)

~~~lean
theorem forced_tip (opt : Optimal G F) (o : Orbit G F (cat L y R :: tip u :: T))
    (eq : singles (cat L y R :: tip u :: T) = singles F)
    (l : Alt G L) (r : Alt G R) (edge : Sees G y u) :
    (∃ v, L = tip v) ∧ (∃ w, R = tip w)
~~~

~~~lean
abbrev unitB (v : CVertex) (y : ℕ) (w : CVertex) := cat (tip v) y (tip w)
~~~

~~~lean
inductive Exchange (G : SplitGraph) (F : List Block) : List Block → Prop
  | base : Exchange G F F
  | perm {H T : List Block} : Exchange G F H → Perm H T → Exchange G F T
  | rev {v w : CVertex} {y : ℕ} {T : List Block} :
      Exchange G F (unitB v y w :: T) → Exchange G F (unitB w y v :: T)
  | swap {v w u : CVertex} {y : ℕ} {T : List Block} :
      Exchange G F (unitB v y w :: tip u :: T) → Sees G y u →
      Exchange G F (tip v :: unitB u y w :: T)
~~~

### [Exchange.sound](Lean/Exchange.lean#L67)

~~~lean
theorem Exchange.sound (s : Exchange G F H) :
    Orbit G F H ∧ singles H = singles F
~~~

~~~lean
def Uset (G : SplitGraph) (F : List Block) (u : CVertex) :=
  ∃ T, Exchange G F (tip u :: T)
~~~

~~~lean
def Yset (G : SplitGraph) (F : List Block) (y : ℕ) :=
  ∃ u, Uset G F u ∧ Sees G y u
~~~

### [U_out](Lean/Exchange.lean#L83)

~~~lean
theorem U_out (h : Uset G F u) : Outside G F u
~~~

~~~lean
def Removed (G : SplitGraph) (F : List Block) (D : Block) :=
  (∃ u, D = tip u ∧ Uset G F u) ∨
  ∃ v y w, D = unitB v y w ∧ Uset G F v ∧ Yset G F y ∧ Uset G F w
~~~

~~~lean
def Covered (G : SplitGraph) (F H : List Block) (a : Vertex) :=
  ∃ D ∈ H, Removed G F D ∧ a ∈ D.vs
~~~

### [swap_sets](Lean/Exchange.lean#L94)

~~~lean
theorem swap_sets (s : Exchange G F (unitB v y w :: tip u :: T)) (edge : Sees G y u) :
    Uset G F v ∧ Uset G F w ∧ Uset G F u ∧ Yset G F y
~~~

### [Exchange.back](Lean/Exchange.lean#L99)

~~~lean
theorem Exchange.back {a : Vertex} (s : Exchange G F H) :
    Covered G F H a → Covered G F F a
~~~

### [removed_points](Lean/Exchange.lean#L130)

~~~lean
theorem removed_points (old : Legal G x (F++P)) (nt : ¬ Traceable G)
    (pr : Protected G x P) (opt : Optimal G F) (hy : Yset G F y) (yi : y ∈ G.I) :
    Covered G F F (pt y)
~~~

### [removed_clique](Lean/Exchange.lean#L153)

~~~lean
theorem removed_clique (hu : Uset G F u) : Covered G F F (cl u)
~~~

~~~lean
def RemovedVertex (G : SplitGraph) (F : List Block) : Vertex → Prop
  | .inl u => Uset G F u
  | .inr i => Yset G F i
~~~

### [covered_only](Lean/Exchange.lean#L161)

~~~lean
theorem covered_only {a : Vertex} (h : Covered G F F a) : RemovedVertex G F a
~~~

~~~lean
def StrictHall (G : SplitGraph) :=
  ∀ S ⊆ G.I, S.Nonempty → ∀ A ⊂ G.K, (∀ y ∈ S, G.N y ⊆ A) → S.card < A.card
~~~

~~~lean
def Minimal (c : ℤ) (G : SplitGraph) :=
  ClassS G c ∧ ¬ Traceable G ∧
    ∀ J : SplitGraph, ClassS J c → J.K.card+J.I.card < G.K.card+G.I.card → Traceable J
~~~

~~~lean
noncomputable def rest (G : SplitGraph) (F : List Block) : SplitGraph := by
  classical
  exact ⟨G.K.filter (fun v => ¬ Uset G F (some v)), G.I.filter (fun i => ¬ Yset G F i), G.edge⟩
~~~

### [rest_support](Lean/Exchange.lean#L185)

~~~lean
theorem rest_support :
    (rest G F).K ⊆ G.K ∧ (rest G F).I ⊆ G.I ∧
    ∀ i ∈ (rest G F).I, (rest G F).N i = G.N i ∧ G.N i ⊆ (rest G F).K
~~~

### [rest_class](Lean/Exchange.lean#L202)

~~~lean
theorem rest_class {c : ℤ} (s : ClassS G c) (nx : (rest G F).I.Nonempty) :
    ClassS (rest G F) c
~~~

~~~lean
def bias : Vertex → ℤ
  | .inl _ => 1
  | .inr _ => -1
~~~

~~~lean
def CliqueEnded (l : List Vertex) :=
  (∃ a, l.head? = some (cl a)) ∧ (∃ b, l.getLast? = some (cl b))
~~~

### [flatten_chain](Lean/Exchange.lean#L239)

~~~lean
theorem flatten_chain (g : ∀ D ∈ F, Alt G D) (h : F ≠ []) :
    IsChain (Link G) (flat F) ∧ CliqueEnded (flat F)
~~~

### [insert_clique_path](Lean/Exchange.lean#L255)

~~~lean
theorem insert_clique_path {l t : List Vertex} (chain : IsChain (Link G) l)
    (pos : 0 < score bias l) (bridge : IsChain (Link G) t) (ends : CliqueEnded t) :
    ∃ p, Perm p (l++t) ∧ ∀ u, IsChain (Link G) (cl u :: l) → IsChain (Link G) (cl u :: p)
~~~

### [ground_nd](Lean/Exchange.lean#L285)

~~~lean
theorem ground_nd (G : SplitGraph) : (ground G).Nodup
~~~

### [ground_bias](Lean/Exchange.lean#L292)

~~~lean
theorem ground_bias (G : SplitGraph) :
    score bias (ground G) = (G.K.card : ℤ) - G.I.card
~~~

~~~lean
noncomputable def takeRemoved (G : SplitGraph) (F : List Block) : List Block := by
  classical
  exact F.filter (fun D => decide (Removed G F D))
~~~

### [takeRemoved_mem](Lean/Exchange.lean#L316)

~~~lean
theorem takeRemoved_mem {a : Vertex} :
    a ∈ flat (takeRemoved G F) ↔ Covered G F F a
~~~

### [full](Lean/Exchange.lean#L321)

~~~lean
theorem full {c : ℤ} (minimal : Minimal c G) (hall : StrictHall G)
    (old : Legal G x (F++P)) (pr : Protected G x P) (opt : Optimal G F) :
    ∀ B ∈ F, single B = 0
~~~

## [Distances.lean](Lean/Distances.lean)

~~~lean
variable {G : SplitGraph} {c : ℤ} {A B S Q E : Finset ℕ} {i u v : ℕ}
~~~

~~~lean
def num (S : Finset ℕ) : ℤ := S.card
~~~

~~~lean
def bit (G : SplitGraph) (u i : ℕ) : ℤ := if G.edge i u then 1 else 0
~~~

~~~lean
def deg (G : SplitGraph) (S : Finset ℕ) (i : ℕ) := ∑ u ∈ S, bit G u i
~~~

~~~lean
def row (G : SplitGraph) (S : Finset ℕ) (u : ℕ) := ∑ i ∈ S, bit G u i
~~~

~~~lean
def diff (G : SplitGraph) (u v i : ℕ) :=
  bit G u i + bit G v i - 2*bit G u i*bit G v i
~~~

### [deg_card](Lean/Distances.lean#L19)

~~~lean
theorem deg_card : deg G S i = num (S.filter (fun u => G.edge i u))
~~~

### [row_card](Lean/Distances.lean#L21)

~~~lean
theorem row_card : row G S u = num (S.filter (fun i => G.edge i u))
~~~

### [num_sub](Lean/Distances.lean#L24)

~~~lean
theorem num_sub (b : S ⊆ A) : num (A \ S) = num A-num S
~~~

### [bound](Lean/Distances.lean#L30)

~~~lean
theorem bound {f : ℕ → ℤ} (h : ∀ i ∈ S, f i ≤ c) : ∑ i ∈ S, f i ≤ num S*c
~~~

### [lower](Lean/Distances.lean#L32)

~~~lean
theorem lower {f : ℕ → ℤ} (h : ∀ i ∈ S, c ≤ f i) : num S*c ≤ ∑ i ∈ S, f i
~~~

### [bit01](Lean/Distances.lean#L35)

~~~lean
theorem bit01 (G : SplitGraph) (u i : ℕ) : bit G u i = 0 ∨ bit G u i = 1
~~~

### [degree_lower](Lean/Distances.lean#L38)

~~~lean
theorem degree_lower (s : ClassS G c) (h : i ∈ G.I) : c ≤ deg G G.K i
~~~

### [row_upper](Lean/Distances.lean#L41)

~~~lean
theorem row_upper (s : ClassS G c) (h : u ∈ G.K) : row G G.I u ≤ c+1
~~~

### [diff_upper](Lean/Distances.lean#L45)

~~~lean
theorem diff_upper (s : ClassS G c) (hu : u ∈ G.K) (hv : v ∈ G.K) :
    ∑ i ∈ G.I, diff G u v i ≤ c
~~~

### [diff_self](Lean/Distances.lean#L60)

~~~lean
theorem diff_self (G : SplitGraph) (u i : ℕ) : diff G u u i = 0
~~~

### [sum_rows](Lean/Distances.lean#L63)

~~~lean
theorem sum_rows (G : SplitGraph) (A S : Finset ℕ) :
    ∑ i ∈ S, deg G A i = ∑ u ∈ A, row G S u
~~~

### [incidence_bound](Lean/Distances.lean#L66)

~~~lean
theorem incidence_bound (s : ClassS G c) (sub : S ⊆ G.I) :
    c*num S ≤ ∑ v ∈ G.K, row G S v
~~~

### [pair_count](Lean/Distances.lean#L71)

~~~lean
theorem pair_count (G : SplitGraph) (A B S : Finset ℕ) :
    ∑ u ∈ A, ∑ v ∈ B, ∑ i ∈ S, diff G u v i =
      ∑ i ∈ S, (num B * deg G A i + num A * deg G B i - 2*deg G A i*deg G B i)
~~~

### [plot_sum](Lean/Distances.lean#L80)

~~~lean
theorem plot_sum (s : ClassS G c) :
    2 * ∑ i ∈ G.I, deg G G.K i * (num G.K-deg G G.K i) ≤
    c*num G.K*(num G.K-1)
~~~

~~~lean
def loss (G : SplitGraph) (c : ℤ) := max 0 (c-(num G.K-num G.I)-1)
~~~

### [excess_sum](Lean/Distances.lean#L100)

~~~lean
theorem excess_sum (s : ClassS G c) (sub : S ⊆ G.I) :
    (∑ i ∈ S, (deg G G.K i-c)) ≤ num G.K+c*(num G.K-num G.I)
~~~

### [degree_est](Lean/Distances.lean#L110)

~~~lean
theorem degree_est (s : ClassS G c)
    (du : ∀ i ∈ G.I, deg G G.K i ≤ num G.I-1) (hi : i ∈ G.I) :
    c*(num G.K-c)-loss G c*(deg G G.K i-c) ≤ deg G G.K i*(num G.K-deg G G.K i)
~~~

### [plot](Lean/Distances.lean#L119)

~~~lean
theorem plot (s : ClassS G c) (du : ∀ i ∈ G.I, deg G G.K i ≤ num G.I-1) :
    2*num G.I*c*(num G.K-c)-2*loss G c*(num G.K+c*(num G.K-num G.I))
      ≤ c*num G.K*(num G.K-1)
~~~

~~~lean
structure Cut (G : SplitGraph) (A B Q : Finset ℕ) : Prop where
  ak : A ⊆ G.K
  bk : B = G.K \ A
  qi : Q ⊆ G.I
  zero : ∀ i ∈ Q, ∀ v ∈ A, bit G v i = 0
~~~

### [Cut.bsub](Lean/Distances.lean#L135)

~~~lean
theorem Cut.bsub (d : Cut G A B Q) : B ⊆ G.K
~~~

### [Cut.split](Lean/Distances.lean#L136)

~~~lean
theorem Cut.split (d : Cut G A B Q) (i : ℕ) :
    deg G B i + deg G A i = deg G G.K i
~~~

### [Cut.onQ](Lean/Distances.lean#L138)

~~~lean
theorem Cut.onQ (d : Cut G A B Q) (h : i ∈ Q) :
    deg G A i = 0 ∧ deg G B i = deg G G.K i
~~~

~~~lean
def sep (G : SplitGraph) (A B : Finset ℕ) (i : ℕ) :=
  num A * deg G B i + num B * deg G A i - 2*deg G B i*deg G A i
~~~

### [cross](Lean/Distances.lean#L146)

~~~lean
theorem cross (s : ClassS G c) (du : ∀ i ∈ G.I, deg G G.K i ≤ num G.I-1)
    (d : Cut G A B Q) :
    (num G.I-num Q)*(4*c*(num G.K-c)-(num A-num B)^2) ≤
    4*loss G c*(num G.K+c*(num G.K-num G.I))+8*c*num A*(num B-num Q)
~~~

### [rows](Lean/Distances.lean#L176)

~~~lean
theorem rows (s : ClassS G c) (d : Cut G A B Q) :
    num B*c*num G.I ≤ num B*((c+1)*num B+num A)+2*c*num A*(num B-num Q)
~~~

### [restrict_row](Lean/Distances.lean#L214)

~~~lean
theorem restrict_row (sub : S ⊆ G.I) (s : ClassS G c) (hu : u ∈ G.K) :
    row G S u ≤ c+1
~~~

### [end_bound](Lean/Distances.lean#L219)

~~~lean
theorem end_bound (s : ClassS G c) (sub : S ⊆ G.I) (ek : E ⊆ G.K)
    {b : ℤ} (ee : ∑ i ∈ S, deg G E i ≤ b) :
    c*num S ≤ (c+1)*(num G.K-num E)+b
~~~

~~~lean
variable {C T : Finset ℕ}
~~~

### [cap_all](Lean/Distances.lean#L229)

~~~lean
theorem cap_all (s : ClassS G c) (ek : E ⊆ G.K) (ci : C ⊆ G.I) (ti : T ⊆ G.I)
    (ends : ∀ i ∈ G.I, i ∉ T → deg G E i ≤ if i ∈ C then 1 else 0) :
    c*(num G.I-num T) ≤ (c+1)*(num G.K-num E)+num C ∧
    c*num G.I ≤ (c+1)*(num G.K-num E)+num C+num E*num T
~~~

### [special_count](Lean/Distances.lean#L250)

~~~lean
theorem special_count (s : ClassS G c) (cut : Cut G A B Q)
    (ci : C ⊆ G.I) (dis : ∀ i ∈ Q, i ∉ C)
    (ea : E ⊆ A) (caps : ∀ i ∈ C, deg G E i ≤ 1)
    (bc : num B = c) (vB : v ∈ B) (miss : ∀ i ∈ C, bit G v i = 0)
    {n t r : ℤ} (nq : n=c+1-num Q) (cn : num C=2*n) (ne : 2 ≤ n)
    (mq : 1 ≤ num Q) (ae : num A-num E=n+t-r) :
    r ≤ t
~~~

## [Ends.lean](Lean/Ends.lean)

~~~lean
variable {G : SplitGraph} {F P T : List Block} {x y : ℕ} {u : CVertex} {D : Block}
~~~

~~~lean
noncomputable def outer (G : SplitGraph) (F : List Block) : Finset ℕ := by
  classical
  exact G.K.filter (fun u => Outside G F (some u))
~~~

~~~lean
noncomputable def layer (G : SplitGraph) (F : List Block) (i : ℤ) :=
  G.I.filter (fun y => mass y (mark G F) F = i)
~~~

### [layer_num](Lean/Ends.lean#L14)

~~~lean
theorem layer_num (G : SplitGraph) (F : List Block) (i : ℤ) :
    num (layer G F i) = tally G F i
~~~

### [outer_num](Lean/Ends.lean#L20)

~~~lean
theorem outer_num (G : SplitGraph) (F : List Block) :
    num (outer G F) = sizeA G F
~~~

~~~lean
def endsOf (F : List Block) (v : CVertex) := ∃ D ∈ F, EndOf D v
~~~

~~~lean
def endList (F : List Block) := F.flatMap (fun D => [cl D.a,cl D.b])
~~~

~~~lean
noncomputable def endRows (G : SplitGraph) (F : List Block) :=
  G.K.filter (fun u => cl (some u) ∈ endList F)
~~~

### [end_mem](Lean/Ends.lean#L33)

~~~lean
theorem end_mem : cl u ∈ endList F ↔ endsOf F u
~~~

### [end_outside](Lean/Ends.lean#L36)

~~~lean
theorem end_outside (h : endsOf F u) : Outside G F u
~~~

### [end_sub](Lean/Ends.lean#L43)

~~~lean
theorem end_sub : endRows G F ⊆ outer G F
~~~

### [clique_of_outside](Lean/Ends.lean#L48)

~~~lean
theorem clique_of_outside (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬Traceable G) (o : Outside G F u) : ∃ v ∈ G.K, u = some v
~~~

### [end_card](Lean/Ends.lean#L57)

~~~lean
theorem end_card (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬Traceable G) (all : ∀ B ∈ F, single B = 0) :
    num (endRows G F) = 2*F.length
~~~

### [cap_location](Lean/Ends.lean#L117)

~~~lean
theorem cap_location (old : Legal G x (F++P)) (one : mass y (mark G F) F = 1) :
    ∃ L R T, Orbit G F (cat L y R :: T) ∧ Alt G L ∧ Alt G R ∧
      ¬ Outside G F L.b ∧ ∀ v, endsOf F v → endsOf (cat L y R :: T) v
~~~

### [cap_row](Lean/Ends.lean#L148)

~~~lean
theorem cap_row (old : Legal G x (F++P)) (m : mass y (mark G F) F = 1) :
    deg G (endRows G F) y ≤ 1
~~~

### [cap_total_edges](Lean/Ends.lean#L162)

~~~lean
theorem cap_total_edges (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ Traceable G) (y : ℕ) (yi : y ∈ G.I) (not2 : y ∉ layer G F 2) :
    deg G (endRows G F) y ≤ if y ∈ layer G F 1 then 1 else 0
~~~

### [cut_data](Lean/Ends.lean#L183)

~~~lean
theorem cut_data (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ Traceable G) :
    Cut G (outer G F) (G.K \ outer G F) (layer G F 0)
~~~

### [x_layer](Lean/Ends.lean#L193)

~~~lean
theorem x_layer (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ Traceable G) : x ∈ layer G F 0
~~~

~~~lean
variable {A B Q : Finset ℕ} {c : ℤ}
~~~

### [base_neighbors](Lean/Ends.lean#L203)

~~~lean
theorem base_neighbors (cut : Cut G A B Q) (yi : y ∈ Q) : G.N y ⊆ B
~~~

### [protected_end](Lean/Ends.lean#L211)

~~~lean
theorem protected_end (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ Traceable G) (s : ClassS G c)
    (h : P.length = 1) (p : num (G.K \ outer G F) = c)
    (ne : (layer G F 1).Nonempty) :
    ∃ v ∈ G.K \ outer G F, ∀ i ∈ layer G F 1, bit G v i = 0
~~~
