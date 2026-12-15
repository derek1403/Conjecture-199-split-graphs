# 階段 D 的定義與定理敘述

Initial 從刪點路徑構造森林並作兩次極值選擇。Main 證明 c ≥ 3 的類別定理。Theorem 把實際連通度、導出樹上界連到類別。保留三個引理參數的組合定理改名為 wow199_split_of_inputs。

本階段共 13 條定理，含 private 輔助引理。

以下依原始碼順序保留共同變數、定義與所有定理的前提和結論，省略證明項。共同命名空間為 Split199。

## [Initial.lean](Lean/Initial.lean)

~~~lean
variable {G : SplitGraph} {x : ℕ} {c : ℤ}
~~~

~~~lean
def Drop (G : SplitGraph) (x : ℕ) : SplitGraph := ⟨G.K,G.I.erase x,G.edge⟩
~~~

### [drop_class](Lean/Initial.lean#L9)

~~~lean
theorem drop_class (s : ClassS G c) (x : ℕ) : ClassS (Drop G x) c
~~~

### [drop_perm](Lean/Initial.lean#L28)

~~~lean
theorem drop_perm (xi : x ∈ G.I) : Perm (pt x :: ground (Drop G x)) (ground G)
~~~

### [adjacent_pair](Lean/Initial.lean#L35)

~~~lean
theorem adjacent_pair {l : List Vertex} (pos : 2 ≤ score bias l) :
    ∃ a b u v, l = a ++ cl u :: cl v :: b
~~~

### [parse](Lean/Initial.lean#L49)

~~~lean
theorem parse {l : List Vertex} (ch : IsChain (Link G) l) (ends : CliqueEnded l) :
    ∃ B F, (∀ D ∈ B::F, Alt G D) ∧ flat (B::F) = l ∧ l.head? = some (cl B.a)
~~~

### [initial_forest](Lean/Initial.lean#L87)

~~~lean
theorem initial_forest (mi : Minimal c G) (xi : x ∈ G.I) (km : G.I.card < G.K.card) :
    ∃ F, Legal G x F
~~~

### [extremal](Lean/Initial.lean#L123)

~~~lean
theorem extremal (mi : Minimal c G) (xi : x ∈ G.I) (km : G.I.card < G.K.card) :
    ∃ F P, Legal G x (F++P) ∧ Protected G x P ∧ Optimal G F
~~~

## [Main.lean](Lean/Main.lean)

~~~lean
variable {G : SplitGraph} {c : ℤ} {x : ℕ} {F P : List Block}
~~~

~~~lean
structure SpRange (G : SplitGraph) (c : ℤ) : Prop where
  kmin : 2*c+1 ≤ num G.K
  kmax : num G.K ≤ 4*c-5
  mmin : c+2 ≤ num G.I
  mmax : num G.I ≤ num G.K-1
  dmax : ∀ y ∈ G.I, num (G.N y) ≤ num G.I-1
~~~

### [data_of_forest](Lean/Main.lean#L17)

~~~lean
theorem data_of_forest (_hc : 3 ≤ c) (mi : Minimal c G) (hall : StrictHall G)
    (sp : SpRange G c) (old : Legal G x (F++P)) (pr : Protected G x P) (opt : Optimal G F) :
    Admissible c (num G.K) (num G.I) P.length (num (G.K \ outer G F))
      (num (layer G F 0)) (num (layer G F 2))
~~~

### [minimal_impossible](Lean/Main.lean#L113)

~~~lean
theorem minimal_impossible (hc : 3 ≤ c) (mi : Minimal c G)
    (hall : StrictHall G) (sp : SpRange G c) : False
~~~

### [traceable_class](Lean/Main.lean#L125)

~~~lean
theorem traceable_class (c : ℤ) (hc : 3 ≤ c)
    (range_input : ∀ H, Minimal c H → SpRange H c)
    (hall_input : ∀ H, Minimal c H → StrictHall H)
    (G : SplitGraph) (s : ClassS G c) : Traceable G
~~~

## [Theorem.lean](Lean/Theorem.lean)

~~~lean
def ConnectedOn (G : SplitGraph) (K I : Finset ℕ) : Prop :=
  ∀ f g : ℕ → Prop,
    (∀ u ∈ K, ∀ v ∈ K, f u ↔ f v) →
    (∀ u ∈ K, ∀ i ∈ I, G.edge i u = true → (f u ↔ g i)) →
    ∃ b : Prop, (∀ u ∈ K, f u ↔ b) ∧ (∀ i ∈ I, g i ↔ b)
~~~

~~~lean
def CutCost (G : SplitGraph) (d : ℤ) : Prop :=
  ∃ K ⊆ G.K, ∃ I ⊆ G.I,
    d = num G.K + num G.I - num K - num I ∧
    (num K + num I ≤ 1 ∨ ¬ConnectedOn G K I)
~~~

~~~lean
def Connectivity (G : SplitGraph) (c : ℤ) :=
  CutCost G c ∧ ∀ d, CutCost G d → c ≤ d
~~~

~~~lean
inductive InducedTree (G : SplitGraph) : Finset ℕ → Finset ℕ → Prop
  | clique (u : ℕ) : InducedTree G {u} ∅
  | point (i : ℕ) : InducedTree G ∅ {i}
  | addK {K I : Finset ℕ} {u : ℕ} : InducedTree G K I → u ∉ K →
      K.card + (I.filter (fun i => G.edge i u)).card = 1 → InducedTree G (insert u K) I
  | addI {K I : Finset ℕ} {i : ℕ} : InducedTree G K I → i ∉ I →
      (K.filter (fun u => G.edge i u)).card = 1 → InducedTree G K (insert i I)
~~~

~~~lean
def TreeBound (G : SplitGraph) (c : ℤ) : Prop :=
  ∀ K ⊆ G.K, ∀ I ⊆ G.I, InducedTree G K I → num K + num I ≤ c+2
~~~

~~~lean
variable {G : SplitGraph} {c : ℤ}
~~~

### [point_min_degree](Lean/Theorem.lean#L37)

~~~lean
theorem point_min_degree (conn : Connectivity G c) {i : ℕ} (hi : i ∈ G.I) :
    c ≤ num (G.N i)
~~~

### [leaf_family](Lean/Theorem.lean#L64)

~~~lean
theorem leaf_family {K I : Finset ℕ} (base : InducedTree G K ∅)
    (adj : ∀ i ∈ I, (K.filter (fun u => G.edge i u)).card=1) :
    InducedTree G K I
~~~

### [translate](Lean/Theorem.lean#L72)

~~~lean
theorem translate (hc : 1 ≤ c) (k : G.K.Nonempty) (conn : Connectivity G c)
    (tr : TreeBound G c) : ClassS G c
~~~

### [wow199_split_of_inputs](Lean/Theorem.lean#L124)

~~~lean
theorem wow199_split_of_inputs
    (range_input : ∀ d : ℤ, 3 ≤ d → ∀ H, Minimal d H → SpRange H d)
    (hall_input : ∀ d : ℤ, 3 ≤ d → ∀ H, Minimal d H → StrictHall H)
    (low_input : ∀ H : SplitGraph, ∀ d : ℤ, 1 ≤ d → d ≤ 2 →
      H.K.Nonempty → ConnectedOn H H.K H.I → Connectivity H d → TreeBound H d → Traceable H)
    (G : SplitGraph) (c : ℤ) (hc : 1 ≤ c) (k : G.K.Nonempty)
    (connected : ConnectedOn G G.K G.I) (conn : Connectivity G c)
    (tr : TreeBound G c) : Traceable G
~~~
