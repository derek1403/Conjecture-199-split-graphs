# 階段 E 的定義與定理敘述

Closure 建立保持不可追蹤性的閉包。Hall、Lower、Upper 分別給出嚴格 Hall 及範圍界。Before 不含團大小上界。Final 證明低連通度及消去三個引理參數後的主定理。

本階段共 32 條定理，含 private 輔助引理。

以下依原始碼順序保留共同變數、定義與所有定理的前提和結論，省略證明項。共同命名空間為 Split199。

## [Closure.lean](Lean/Closure.lean)

~~~lean
variable {G H : SplitGraph} {a b r t : Vertex} {l p q : List Vertex} {u i : ℕ}
~~~

### [link_symm](Lean/Closure.lean#L7)

~~~lean
theorem link_symm (h : Link G a b) : Link G b a
~~~

### [chain_rev](Lean/Closure.lean#L10)

~~~lean
theorem chain_rev (h : l.IsChain (Link G)) : l.reverse.IsChain (Link G)
~~~

### [chain_cat](Lean/Closure.lean#L13)

~~~lean
theorem chain_cat (h : p.IsChain (Link G)) (g : q.IsChain (Link G))
    (e : p.getLast? = some a) (f : q.head? = some b) (ab : Link G a b) :
    (p++q).IsChain (Link G)
~~~

### [cycle_delete](Lean/Closure.lean#L19)

~~~lean
theorem cycle_delete (cover : l.Perm (z :: ground G)) (ch : l.IsChain (Link G))
    (front : l.head? = some a) (back : l.getLast? = some b) (edge : Link G b a) :
    Traceable G
~~~

~~~lean
noncomputable def touch (G : SplitGraph) (a b : Vertex) : ℤ := by
  classical
  exact if Link G a b then 1 else 0
~~~

### [touch_bound](Lean/Closure.lean#L39)

~~~lean
theorem touch_bound (G : SplitGraph) (a b : Vertex) : touch G a b ≤ 1
~~~

~~~lean
def Barrier (G : SplitGraph) (a b : Vertex) (l : List Vertex) :=
  ∀ p q, l = p++q → ∀ r t, p.getLast? = some r → q.head? = some t →
    Link G b r → Link G a t → False
~~~

### [barrier_count](Lean/Closure.lean#L46)

~~~lean
theorem barrier_count (bar : Barrier G a b l) (head : l.head? = some r)
    (last : l.getLast? = some t) :
    score (touch G a) l + score (touch G b) l ≤
      (l.length:ℤ)-1 + touch G a r + touch G b t
~~~

### [barrier_of_nt](Lean/Closure.lean#L73)

~~~lean
theorem barrier_of_nt (nt : ¬Traceable G) (cover : l.Perm (z::ground G))
    (ch : l.IsChain (Link G)) (head : l.head? = some a) (last : l.getLast? = some b) :
    Barrier G a b l
~~~

### [bad_edge](Lean/Closure.lean#L88)

~~~lean
theorem bad_edge (h : IsChain (Link H) l) (g : ¬ IsChain (Link G) l) :
    ∃ p q a b, l=p++a::b::q ∧ Link H a b ∧ ¬ Link G a b
~~~

~~~lean
def plus (G : SplitGraph) (i u : ℕ) : SplitGraph :=
  ⟨G.K,G.I, fun j v => decide (j=i ∧ v=u) || G.edge j v⟩
~~~

### [plus_edge](Lean/Closure.lean#L104)

~~~lean
theorem plus_edge (e : Link (plus G i u) a b) (n : ¬ Link G a b) :
    (a=pt i ∧ b=cl (some u)) ∨ (a=cl (some u) ∧ b=pt i)
~~~

### [plus_avoid](Lean/Closure.lean#L128)

~~~lean
theorem plus_avoid (h : l.IsChain (Link (plus G i u))) (miss : a ∉ l)
    (which : a = pt i ∨ a = cl (some u)) : l.IsChain (Link G)
~~~

### [arc_plus](Lean/Closure.lean#L134)

~~~lean
theorem arc_plus (path : l.Perm (ground G)) (h : l.IsChain (Link (plus G i u)))
    (eq : l = p ++ a::b::q) (e : (a=pt i ∧ b=cl (some u)) ∨ (a=cl (some u) ∧ b=pt i)) :
    ∃ w, Perm w (z::ground G) ∧ IsChain (Link G) w ∧
      w.head?=some a ∧ w.getLast?=some b
~~~

### [touch_score](Lean/Closure.lean#L161)

~~~lean
theorem touch_score (G : SplitGraph) (i u : ℕ) :
    score (touch G (pt i)) (z::ground G) = 1 + deg G G.K i ∧
    score (touch G (cl (some u))) (z::ground G) = 1 + num G.K + row G G.I u
~~~

### [closed_edge](Lean/Closure.lean#L178)

~~~lean
theorem closed_edge (nt : ¬ Traceable G) (_miss : G.edge i u ≠ true)
    (yes : Traceable (plus G i u)) : deg G G.K i + row G G.I u ≤ num G.I-1
~~~

~~~lean
def ExtendsG (G H : SplitGraph) : Prop :=
  H.K = G.K ∧ H.I = G.I ∧ ∀ i u, G.edge i u = true → H.edge i u = true
~~~

~~~lean
def ClosedG (H : SplitGraph) : Prop :=
  ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u ≠ true →
    deg H H.K i + row H H.I u ≤ num H.I-1
~~~

~~~lean
def holes (G : SplitGraph) : Finset (ℕ × ℕ) :=
  (G.I ×ˢ G.K).filter (fun p => G.edge p.1 p.2 ≠ true)
~~~

### [close_exists](Lean/Closure.lean#L206)

~~~lean
theorem close_exists (nt : ¬Traceable G) :
    ∃ H, ExtendsG G H ∧ ¬ Traceable H ∧ ClosedG H
~~~

### [complete_trace](Lean/Closure.lean#L229)

~~~lean
theorem complete_trace (m : num G.I ≤ num G.K+1)
    (a : ∀ i ∈ G.I, ∀ u ∈ G.K, G.edge i u = true) : Traceable G
~~~

## [Hall.lean](Lean/Hall.lean)

~~~lean
variable {G H : SplitGraph} {c : ℤ} {A S : Finset ℕ} {i u v : ℕ}
~~~

### [size_mono](Lean/Hall.lean#L7)

~~~lean
theorem size_mono (h : S ⊆ A) : num S ≤ num A
~~~

### [density](Lean/Hall.lean#L10)

~~~lean
theorem density (s : ClassS G c) :
    c*num G.I ≤ num G.K*(c+1) ∧ 2*num G.I ≤ 2*c+num G.K+1
~~~

### [missing](Lean/Hall.lean#L25)

~~~lean
theorem missing (s : ClassS G c) (nt : ¬ Traceable G) :
    ∃ H : SplitGraph, (∀ i u, G.edge i u = true → H.edge i u = true) ∧
      (∀ i ∈ G.I, ∀ u ∈ G.K, H.edge i u ≠ true →
        deg H G.K i + row H G.I u ≤ num G.I-1) ∧
      (∃ i ∈ G.I, ∃ u ∈ G.K, H.edge i u ≠ true)
~~~

### [dmono](Lean/Hall.lean#L44)

~~~lean
theorem dmono (e : ∀ i u, G.edge i u = true → H.edge i u = true) (A : Finset ℕ) (i : ℕ) :
    deg G A i ≤ deg H A i
~~~

### [rmono](Lean/Hall.lean#L49)

~~~lean
theorem rmono (e : ∀ i u, G.edge i u = true → H.edge i u = true) (A : Finset ℕ) (u : ℕ) :
    row G A u ≤ row H A u
~~~

### [sharp](Lean/Hall.lean#L54)

~~~lean
theorem sharp {f : ℕ → ℤ} (h : ∀ i ∈ S, f i ≤ c) (b : num S*c ≤ ∑ i ∈ S, f i)
    (hi : i ∈ S) : f i = c
~~~

### [away](Lean/Hall.lean#L60)

~~~lean
theorem away (s : ClassS G c) (ss : S ⊆ G.I) (hu : u ∈ G.K) (hv : v ∈ G.K)
    (zero : ∀ i ∈ S, G.edge i v ≠ true) :
    row G S u ≤ c ∧ (row G S u = c → ∀ j ∈ G.I \ S, G.edge j u = G.edge j v)
~~~

### [small_square](Lean/Hall.lean#L79)

~~~lean
theorem small_square (s : ClassS G c) (ss : S ⊆ G.I) (ak : A ⊆ G.K)
    (sz : num S = num A) (pos : 0 < num A) (reg : ∀ i ∈ S, deg G A i = c) :
    num A < 2*c
~~~

### [strict_hall](Lean/Hall.lean#L103)

~~~lean
theorem strict_hall (s : ClassS G c) (nt : ¬ Traceable G) : StrictHall G
~~~

## [Lower.lean](Lean/Lower.lean)

~~~lean
variable {G : SplitGraph} {c : ℤ}
~~~

### [lower_range](Lean/Lower.lean#L7)

~~~lean
theorem lower_range (s : ClassS G c) (nt : ¬Traceable G) :
    2*c+1 ≤ num G.K ∧ c+2 ≤ num G.I
~~~

### [lower_bounds](Lean/Lower.lean#L88)

~~~lean
theorem lower_bounds (s : ClassS G c) (nt : ¬Traceable G) :
    2*c+1 ≤ num G.K ∧ c+2 ≤ num G.I ∧ num G.I ≤ num G.K-1
~~~

## [Upper.lean](Lean/Upper.lean)

~~~lean
structure Before (c k m h p q t : ℤ) : Prop where
  kmin : 2*c+1 ≤ k
  mmax : m ≤ k-1
  flag : h = 0 ∨ h = 1
  pmin : c ≤ p
  pmax : p ≤ k-1
  qmin : 1 ≤ q
  qmax : q ≤ p-1
  counts : m = q + 2*(p-q+2-h) + t
  cap : c*(m-t) ≤ (c+1)*(k-2*(k-m+2-h))+2*(p-q+2-h)
  plot : 2*m*c*(k-c)-2*max 0 (c-(k-m)-1)*(k+c*(k-m)) ≤ c*k*(k-1)
  cross : (m-q)*(4*c*(k-c)-(k-p-p)^2) ≤
    4*max 0 (c-(k-m)-1)*(k+c*(k-m))+8*c*(k-p)*(p-q)
  rows : p*c*m ≤ p*((c+1)*p+(k-p))+2*c*(k-p)*(p-q)
~~~

### [upper_range](Lean/Upper.lean#L22)

~~~lean
theorem upper_range {c k m h p q t : ℤ} (hc : 1 ≤ c)
    (T : Before c k m h p q t) : k ≤ 4*c-5
~~~

~~~lean
variable {G : SplitGraph} {c : ℤ} {x : ℕ} {F P : List Block}
~~~

### [before_forest](Lean/Upper.lean#L105)

~~~lean
theorem before_forest (mi : Minimal c G) (old : Legal G x (F++P))
    (pr : Protected G x P) (opt : Optimal G F) :
    num (G.N x) ≤ num G.I-1 ∧
    ((∀ i ∈ G.I, deg G G.K i ≤ num G.I-1) →
      Before c (num G.K) (num G.I) P.length (num (G.K \ outer G F))
        (num (layer G F 0)) (num (layer G F 2)))
~~~

### [sp_range](Lean/Upper.lean#L188)

~~~lean
theorem sp_range (mi : Minimal c G) : SpRange G c
~~~

## [Final.lean](Lean/Final.lean)

### [low_class](Lean/Final.lean#L4)

~~~lean
theorem low_class (c : ℤ) (hc : c ≤ 2) (G : SplitGraph) (s : ClassS G c) : Traceable G
~~~

### [low_connectivity](Lean/Final.lean#L20)

~~~lean
theorem low_connectivity (G : SplitGraph) (c : ℤ) (hc : 1 ≤ c) (low : c ≤ 2)
    (k : G.K.Nonempty) (_connected : ConnectedOn G G.K G.I) (conn : Connectivity G c)
    (tr : TreeBound G c) : Traceable G
~~~

### [wow199_split](Lean/Final.lean#L25)

~~~lean
theorem wow199_split
    (G : SplitGraph) (c : ℤ) (hc : 1 ≤ c) (k : G.K.Nonempty)
    (connected : ConnectedOn G G.K G.I) (conn : Connectivity G c)
    (tr : TreeBound G c) : Traceable G
~~~
