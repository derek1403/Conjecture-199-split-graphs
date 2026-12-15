import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Split199
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

/-- The paper's tuple domain. All arithmetic is over the integers. -/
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

private theorem half_aux {c k p q e s H : ℤ} (hc : 12 ≤ c) (hk : 2*c+1 ≤ k)
    (hp : c ≤ p) (he : e = k-p) (hs : 1 ≤ s) (he' : 2*s+2 ≤ e)
    (hk' : k ≤ 2*c+2*s) (hH : H = c*s+k)
    (row : p*(c*e-H) ≤ 2*c*e*(p-q)) (hd : p-q ≤ e-2*s-1) :
    2*q ≤ k := by
  by_contra! bad
  have cp : 0 < c := by omega
  have ep : 0 < e := by omega
  have Hp : 0 < H := by nlinarith
  have H6 : 6*H ≤ 7*c*s+12*c := by nlinarith
  have pos : 0 < c*e-H := by nlinarith [mul_le_mul_of_nonneg_left he' cp.le]
  have u : c*e^2 < p*H := by
    have := mul_lt_mul_of_pos_left (show 2*(p-q) < p-e by omega) (mul_pos cp ep)
    linarith only [this,row]
  have v : p*(c*e-H) ≤ 2*c*e*(e-2*s-1) := by
    nlinarith only [row, mul_le_mul_of_nonneg_left hd (mul_pos cp ep).le]
  have quad : c*e^2 - 3*H*e + 2*H*(2*s+1) < 0 := by
    have w := mul_lt_mul_of_pos_right u pos
    have z := mul_le_mul_of_nonneg_right v Hp.le
    apply lt_of_mul_lt_mul_left _ (mul_pos cp ep).le
    linarith only [w,z]
  by_cases ss : 2 ≤ s
  · have disc : 9*H < 8*c*(2*s+1) := by nlinarith
    linarith only [sq_nonneg (2*c*e-3*H), mul_lt_mul_of_pos_left quad cp,
      mul_lt_mul_of_pos_left disc Hp]
  · have s1 : s = 1 := by omega
    subst s
    have small : 6*H ≤ 19*c := by linarith
    by_cases el : 7 ≤ e
    · have sq : 0 ≤ 2*e^2-19*e+38 := by nlinarith
      linarith only [quad,mul_nonneg cp.le sq,
        mul_le_mul_of_nonneg_right small (show 0 ≤ e-2 by omega)]
    · have l : 0 ≤ 12*(c*e-H)-10*c*(e-2*1-1) := by nlinarith
      have : 5*p ≤ 12*e := by
        apply le_of_mul_le_mul_right _ pos
        linarith only [v,mul_nonneg ep.le l]
      omega

private theorem low_aux {c s b h q t : ℤ} (hc : 12 ≤ c) (hb : b ≤ s)
    (hf : h = 0 ∨ h = 1) (hq : 1 ≤ q)
    (cap : c*(s-2*h-t) ≤ 2*b-s-q-t-4+2*h) : s+1-2*h ≤ t := by
  by_contra! bad
  have h1 : h ≤ 1 := by omega
  nlinarith [mul_nonneg (show 0 ≤ c-1 by omega) (show 0 ≤ s-2*h-t by omega)]

private theorem estimate {c k s a b q j M : ℤ} (hc : 12 ≤ c)
    (ha : 1 ≤ a) (hak : a < 2*c) (hs : 1 ≤ s)
    (hk : k = 2*c+a) (hb : b = a-s) (hb' : b ≤ s)
    (hq : 2*j+1 ≤ q) (hj : 0 ≤ j)
    (plot : c*k*(b-s-1)+2*(k+c*s)*min c (s+1) ≤ 0)
    (hm : M = 4*(k+c*s)*min c (s+1)+(q-b)*(a-2*j)^2) :
    (s < c ∧ 4*s^2*(c-s)+4*c*s+4*k*(s+1) ≤ M) ∨ 2*c*k < M := by
  have cp : 0 < c := by omega
  have kp : 0 < k := by omega
  have sp : 0 < s := by omega
  have bound : -max 0 b * a^2 ≤ (q-b)*(a-2*j)^2 := by
    have zero : 0 ≤ max 0 b := by omega
    have lo := mul_nonneg zero (sq_nonneg a)
    by_cases w : a < 2*j
    · linarith only [lo,mul_nonneg (show 0 ≤ q-b by omega) (sq_nonneg (a-2*j))]
    · have sq : (a-2*j)^2 ≤ a^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left sq zero,
        mul_nonneg (show 0 ≤ q-b+max 0 b by omega) (sq_nonneg (a-2*j))]
  by_cases sc : s < c
  · left
    refine ⟨sc, ?_⟩
    rw [min_eq_right (by omega : s+1 ≤ c)] at hm
    have sq : a^2 ≤ 4*s^2 := by nlinarith [show a ≤ 2*s by omega]
    linarith only [hm,bound,mul_le_mul_of_nonneg_left sq sp.le,
      mul_le_mul_of_nonneg_right (show max 0 b ≤ s by omega) (sq_nonneg a)]
  · right
    rw [min_eq_left (by omega : c ≤ s+1)] at hm plot
    have bnd : 3*max 0 b ≤ 2*c := by
      have bb : 2*b*(c+a) ≤ a^2-k := by
        apply le_of_mul_le_mul_left _ cp
        rw [hk,hb] at plot ⊢
        linarith only [plot]
      have : 3*b ≤ 2*c := by
        apply le_of_mul_le_mul_right _ (show 0 < 2*(c+a) by omega)
        nlinarith [mul_nonneg (show 0 ≤ 2*c-a by omega) (show 0 ≤ 2*c+3*a by omega)]
      omega
    have sq : a^2 ≤ 4*c^2 := by nlinarith
    have lo : 4*c^3 ≤ 3*M := by
      linarith only [hm,bound,mul_le_mul_of_nonneg_right bnd (sq_nonneg a),
        mul_le_mul_of_nonneg_left sq cp.le,
        mul_nonneg (sq_nonneg c) (show 0 ≤ s-c by omega),mul_pos cp kp]
    linarith only [lo,mul_pos cp (show 0 < 4*c-k by omega),
      mul_nonneg (sq_nonneg c) (show 0 ≤ c-6 by omega)]

private theorem large_s {c k s M : ℤ} (hc : 12 ≤ c) (hs : 3 ≤ s)
    (hk : k ≤ 2*c+2*s) (kp : 0 < k) (sc : s < c)
    (ub : c*(s-2) ≤ 2*s^2-4)
    (lo : 4*s^2*(c-s)+4*c*s+4*k*(s+1) ≤ M) : 2*c*k < M := by
  have cs : c ≤ 2*s+8 := by
    apply le_of_mul_le_mul_right _ (show 0 < s-2 by omega)
    linarith
  have cp : 0 < c := by omega
  by_cases sm : c ≤ 2*s+2
  · linarith only [lo,mul_nonneg (sq_nonneg s) (show 0 ≤ c-s by omega),
      mul_pos cp (show 0 < s by omega),mul_le_mul_of_nonneg_left sm kp.le]
  · have d := mul_le_mul_of_nonneg_left (show c-2*s-2 ≤ 6 by omega) kp.le
    have r : 4*s^2*(c-s)+4*c*s > 36*c := by
      by_cases ss : s = 3
      · subst s
        linarith
      · have ss' : 16 ≤ s^2 := by nlinarith [show 4 ≤ s by omega]
        linarith only [mul_le_mul_of_nonneg_right ss' (show 0 ≤ c-s by omega),
          mul_le_mul_of_nonneg_left (show 4 ≤ s by omega) cp.le,sm,cp]
    linarith

private theorem last {c k s a b q j : ℤ} (hc : 12 ≤ c) (ha : 1 ≤ a)
    (hs : 1 ≤ s) (ss : s ≤ 2) (hk : k = 2*c+a) (hb : b = a-s)
    (hq : q = s-b+2*j+1) (hj : 1 ≤ j) (qp : 0 < q) (half : 2*q ≤ k)
    (cr : 2*c*(2*j*(k-2*q)+a*q-k)+4*(k+c*s)*min c (s+1)+(q-b)*(a-2*j)^2 ≤ 0)
    (pos : 0 < 4*(k+c*s)*min c (s+1)+(q-b)*(a-2*j)^2) : False := by
  have cp : 0 < c := by omega
  have need : 2*j*(k-2*q)+a*q < k := by
    by_contra! un
    linarith only [cr,pos,mul_nonneg cp.le (sub_nonneg.mpr un)]
  have a1 : a = 1 := by
    by_contra! un
    nlinarith [show 2 ≤ a by omega]
  subst a
  have rem : (2*j-1)*(k-2*q) < q := by linarith
  have jq : s < j := by
    by_contra! js
    have q8 : q ≤ 8 := by omega
    have h9 : 9 ≤ k-2*q := by omega
    nlinarith
  have cq : q = c := by
    by_contra! un
    have two : 2 ≤ k-2*q := by omega
    nlinarith [show 2*s+2*j ≤ 4*j-2 by omega]
  have sq : 2*c ≤ (1-2*j)^2 := by
    have : 2*j-1 ≥ c-5 := by omega
    nlinarith
  have gap : 2*c*q ≤ (q-b)*(1-2*j)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left sq qp.le,
        mul_nonneg (show 0 ≤ -b by omega) (sq_nonneg (1-2*j))]
  have pd : 0 < (k+c*s)*min c (s+1) := by
    exact mul_pos (by nlinarith) (by omega)
  linarith only [gap,pd,cr, mul_nonneg cp.le
    (show 0 ≤ 2*j*(k-2*q)+2*q-k by nlinarith)]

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
      4*c*j*(k-2*q)+2*c*a*q+(q-b)*(a-2*j)^2 ≤ 0) : False := by
  have cp : 0 < c := by omega
  have kp : 0 < k := by omega
  have bs : b ≤ s := by
    by_contra! bad
    have pd : 0 < (k+c*s)*min c (s+1) := mul_pos (by nlinarith) (by omega)
    linarith only [plot,pd, mul_nonneg (mul_pos cp kp).le (show 0 ≤ b-s-1 by omega)]
  have low := low_aux hc bs hf hq cap
  have half := half_aux (e:=k-p) (H:=c*s+k) hc (show 2*c+1 ≤ k by omega)
    (show c ≤ p by omega) rfl hs (by omega) (by omega) rfl row (by omega)
  let M := 4*(k+c*s)*min c (s+1)+(q-b)*(a-2*j)^2
  have est := estimate (M:=M) hc ha hak hs hk hb bs (by omega : 2*j+1 ≤ q) hj plot rfl
  have ck : 0 < 2*c*k := by positivity
  have pos : 0 < M := by
    rcases est with ⟨sc,lo⟩|hi
    · have : 0 < 4*s^2*(c-s)+4*c*s+4*k*(s+1) := by
        have : 0 < c-s := by omega
        positivity
      exact this.trans_le lo
    · exact ck.trans hi
  have clean : 2*c*k*(t-s+2-2*h)+M ≤ 0 := by
    have j0 := mul_nonneg (mul_nonneg cp.le hj) (show 0 ≤ k-2*q by omega)
    have a0 := mul_nonneg (mul_nonneg cp.le (show 0 ≤ a by omega)) (show 0 ≤ q by omega)
    dsimp [M]
    linarith only [cross,j0,a0]
  have neg : t-s+2-2*h < 0 := by
    by_contra! bad
    linarith only [mul_nonneg ck.le bad,clean,pos]
  have h1 : h = 1 := by omega
  have ts : t = s-1 := by omega
  have j1 : 1 ≤ j := by
    by_contra! bad
    have := spec h1 (by omega)
    omega
  have qq : q = s-b+2*j+1 := by omega
  clear ct
  subst h t
  have ub : M ≤ 2*c*k := by linarith only [clean]
  rcases est with ⟨sc,lo⟩|hi
  · by_cases big : 3 ≤ s
    · have z : c*(s-2) ≤ 2*s^2-4 := by linarith only [tot,bs,hq]
      exact (large_s hc big (by omega) kp sc z lo).not_ge ub
    · refine last hc ha hs (by omega) hk hb qq j1 (by omega) half ?_ pos
      linarith only [cross]
  · exact hi.not_ge ub

theorem no_admissible_tuple (c k m h p q t : ℤ) (hc : 12 ≤ c)
    (T : Admissible c k m h p q t) : False := by
  rcases T with ⟨k1,k2,m1,m2,hf,p1,p2,q1,q2,t1,ct,cap,tot,spec,plot,cross,row⟩
  have eq : max 0 (c-(k-m)-1) = c-min c (k-m+1) := by omega
  rw [eq] at plot cross
  apply eliminate (a:=k-2*c) (b:=m-2*c) (j:=p-c) (s:=k-m)
    hc (by omega) (by omega) (by omega) (by omega : k = 2*c+(k-2*c))
    (by omega) (by omega : p=c+(p-c)) hf (by omega) q1 q2
    (by omega : t=m-2*c+q-2*(p-c)-4+2*h) _ _ spec
  all_goals
    have u := congrArg (fun x : ℤ => c*k*x) ct
    linarith only [u,ct,cap,tot,plot,row,cross]

end Split199
