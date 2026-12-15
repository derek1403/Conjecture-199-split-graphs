# 階段 A 的定義與定理敘述

整數參數消去。引理 half 的輸入只取列和不等式與先前已知的參數限制，half_aux 在證明內推出 2q ≤ k。有限版在核心內計算。

本階段共 10 條定理，含 private 輔助引理。

以下依原始碼順序保留共同變數、定義與所有定理的前提和結論，省略證明項。共同命名空間為 Split199。

## [A.lean](Lean/A.lean)

~~~lean
structure Admissible (c k m h p q t : ℤ) : Prop where
  kmin : 2*c+1 ≤ k
  kmax : k ≤ 4*c-5
  mmin : c+2 ≤ m
  mmax : m ≤ k-1
  flag : h = 0 ∨ h = 1
  pmin : c ≤ p
  pmax : p ≤ k-1
  qmin : 1 ≤ q
  qmax : q ≤ p-1
  tmin : 0 ≤ t
  counts : m = q + 2*(p-q+2-h) + t
  cap : c*(m-t) ≤ (c+1)*(k-2*(k-m+2-h))+2*(p-q+2-h)
  total : c*m ≤ (c+1)*(k-2*(k-m+2-h))+2*(p-q+2-h)+2*(k-m+2-h)*t
  special : h = 1 → p = c → k-m+2-h ≤ t
  plot : 2*m*c*(k-c)-2*max 0 (c-(k-m)-1)*(k+c*(k-m)) ≤ c*k*(k-1)
  cross : (m-q)*(4*c*(k-c)-(k-p-p)^2) ≤
    4*max 0 (c-(k-m)-1)*(k+c*(k-m))+8*c*(k-p)*(p-q)
  rows : p*c*m ≤ p*((c+1)*p+(k-p))+2*c*(k-p)*(p-q)
~~~

### [half_aux](Lean/A.lean#L30)

~~~lean
private theorem half_aux {c k p q e s H : ℤ} (hc : 12 ≤ c) (hk : 2*c+1 ≤ k)
    (hp : c ≤ p) (he : e = k-p) (hs : 1 ≤ s) (he' : 2*s+2 ≤ e)
    (hk' : k ≤ 2*c+2*s) (hH : H = c*s+k)
    (row : p*(c*e-H) ≤ 2*c*e*(p-q)) (hd : p-q ≤ e-2*s-1) :
    2*q ≤ k
~~~

### [low_aux](Lean/A.lean#L68)

~~~lean
private theorem low_aux {c s b h q t : ℤ} (hc : 12 ≤ c) (hb : b ≤ s)
    (hf : h = 0 ∨ h = 1) (hq : 1 ≤ q)
    (cap : c*(s-2*h-t) ≤ 2*b-s-q-t-4+2*h) : s+1-2*h ≤ t
~~~

### [estimate](Lean/A.lean#L75)

~~~lean
private theorem estimate {c k s a b q j M : ℤ} (hc : 12 ≤ c)
    (ha : 1 ≤ a) (hak : a < 2*c) (hs : 1 ≤ s)
    (hk : k = 2*c+a) (hb : b = a-s) (hb' : b ≤ s)
    (hq : 2*j+1 ≤ q) (hj : 0 ≤ j)
    (plot : c*k*(b-s-1)+2*(k+c*s)*min c (s+1) ≤ 0)
    (hm : M = 4*(k+c*s)*min c (s+1)+(q-b)*(a-2*j)^2) :
    (s < c ∧ 4*s^2*(c-s)+4*c*s+4*k*(s+1) ≤ M) ∨ 2*c*k < M
~~~

### [large_s](Lean/A.lean#L119)

~~~lean
private theorem large_s {c k s M : ℤ} (hc : 12 ≤ c) (hs : 3 ≤ s)
    (hk : k ≤ 2*c+2*s) (kp : 0 < k) (sc : s < c)
    (ub : c*(s-2) ≤ 2*s^2-4)
    (lo : 4*s^2*(c-s)+4*c*s+4*k*(s+1) ≤ M) : 2*c*k < M
~~~

### [last](Lean/A.lean#L140)

~~~lean
private theorem last {c k s a b q j : ℤ} (hc : 12 ≤ c) (ha : 1 ≤ a)
    (hs : 1 ≤ s) (ss : s ≤ 2) (hk : k = 2*c+a) (hb : b = a-s)
    (hq : q = s-b+2*j+1) (hj : 1 ≤ j) (qp : 0 < q) (half : 2*q ≤ k)
    (cr : 2*c*(2*j*(k-2*q)+a*q-k)+4*(k+c*s)*min c (s+1)+(q-b)*(a-2*j)^2 ≤ 0)
    (pos : 0 < 4*(k+c*s)*min c (s+1)+(q-b)*(a-2*j)^2) : False
~~~

### [eliminate](Lean/A.lean#L174)

~~~lean
private theorem eliminate {c k s a b h p q t j : ℤ} (hc : 12 ≤ c)
    (ha : 1 ≤ a) (hak : a < 2*c) (hs : 1 ≤ s)
    (hk : k = 2*c+a) (hb : b = a-s) (hp : p = c+j)
    (hf : h = 0 ∨ h = 1) (hj : 0 ≤ j) (hq : 1 ≤ q) (hqp : q ≤ p-1)
    (ct : t = b+q-2*j-4+2*h)
    (cap : c*(s-2*h-t) ≤ 2*b-s-q-t-4+2*h)
    (tot : c*(s-2*h) ≤ 2*b-s-q-4+2*h+(2*(s+2-h)-1)*t)
    (spec : h = 1 → p = c → s+2-h ≤ t)
    (plot : c*k*(b-s-1)+2*(k+c*s)*min c (s+1) ≤ 0)
    (row : p*(c*(k-p)-(c*s+k)) ≤ 2*c*(k-p)*(p-q))
    (cross : 2*c*k*(t-s+2-2*h)+4*(k+c*s)*min c (s+1)+
      4*c*j*(k-2*q)+2*c*a*q+(q-b)*(a-2*j)^2 ≤ 0) : False
~~~

### [no_admissible_tuple](Lean/A.lean#L231)

~~~lean
theorem no_admissible_tuple (c k m h p q t : ℤ) (hc : 12 ≤ c)
    (T : Admissible c k m h p q t) : False
~~~

## [Finite.lean](Lean/Finite.lean)

~~~lean
def sweep (lo hi : ℤ) (f : ℤ → Bool) : Bool :=
  (List.range (hi+1-lo).toNat).all fun i => f (lo + i)
~~~

### [take_at](Lean/Finite.lean#L9)

~~~lean
private theorem take_at {lo hi i : ℤ} {f : ℤ → Bool} (h : sweep lo hi f = true)
    (l : lo ≤ i) (u : i ≤ hi) : f i = true
~~~

~~~lean
def checkC (c : ℤ) : Bool :=
  sweep (2*c+1) (4*c-5) fun k =>
  sweep (c+2) (k-1) fun m =>
  let s := k-m
  let L := max 0 (c-s-1)
  let D := k+c*s
  if 2*m*c*(k-c)-2*L*D ≤ c*k*(k-1) then
    sweep 0 1 fun h =>
    sweep c (m-5+2*h) fun p =>
    sweep (max 1 (2*p+4-2*h-m)) (p-1) fun q =>
    let r := s+2-h
    let n := p-q+2-h
    let t := m-q-2*n
    let cap := (c+1)*(k-2*r)+2*n
    let e := k-p
    decide (¬ (c*(m-t) ≤ cap ∧ c*m ≤ cap+2*r*t ∧ (h=1 → p=c → r ≤ t) ∧
      p*c*m ≤ p*((c+1)*p+e)+2*c*e*(p-q) ∧
      (m-q)*(4*c*(k-c)-(e-p)^2) ≤ 4*L*D+8*c*e*(p-q)))
  else true
~~~

### [checked](Lean/Finite.lean#L35)

~~~lean
private theorem checked : sweep 3 11 checkC = true
~~~

### [no_admissible_tuple_small](Lean/Finite.lean#L37)

~~~lean
theorem no_admissible_tuple_small (c k m h p q t : ℤ) (hc : 3 ≤ c) (hc' : c ≤ 11)
    (T : Admissible c k m h p q t) : False
~~~
