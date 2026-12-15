import Lower
namespace Split199
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

/-- Necessary conditions before using any upper bound on the clique. -/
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

theorem upper_range {c k m h p q t : ℤ} (hc : 1 ≤ c)
    (T : Before c k m h p q t) : k ≤ 4*c-5 := by
  obtain ⟨k1,m2,hf,p1,p2,q1,q2,ct,cap,plot,cross,row⟩ := T
  by_contra! bad
  let s := k-m
  let b := m-2*c
  let d := 2*m-k
  have cp : 0 < c := hc
  have kp : 0 < k := by omega
  have sp : 1 ≤ s := by omega
  have ht : h ≤ 1 := by omega
  have pl : c*k*(b-s-1)+2*(k+c*s)*min c (s+1) ≤ 0 := by
    rw [show max 0 (c-(k-m)-1) = c-min c (s+1) by omega] at plot
    unfold b s at *
    linarith only [plot]
  have bs : b ≤ s := by
    by_contra! f
    have pd : 0 < (k+c*s)*min c (s+1) := mul_pos (by nlinarith) (by omega)
    linarith only [pl,pd,mul_nonneg (mul_pos cp kp).le (show 0 ≤ b-s-1 by omega)]
  have ca : c*(s-2*h-t) ≤ 2*b-s-q-t-4+2*h := by
    unfold b s
    linarith only [ct,cap]
  have low : s+1-2*h ≤ t := by
    by_contra! f
    linarith only [ca,bs,q1,ht,mul_nonneg (show 0 ≤ c-1 by omega) (show 0 ≤ s-2*h-t by omega)]
  have dp : p+2 ≤ d := by omega
  have large : c ≤ s+1 := by
    by_contra! f
    have g : s=c-2 := by omega
    have y : k=4*c-4 := by omega
    rw [min_eq_right (by omega : s+1 ≤ c),show b-s-1 = -1 by omega,g,y] at pl
    have w : 2*c < 4*c-4+c*(c-2) := by nlinarith
    linarith only [pl,mul_lt_mul_of_pos_right w (show 0 < c-1 by omega)]
  have z : max 0 (c-(k-m)-1) = 0 := by omega
  rw [z] at plot cross
  have pl2 : d*(k-c) ≤ k*(c-1) := by
    apply le_of_mul_le_mul_left _ cp
    unfold d; linarith only [plot]
  have big : 9 ≤ c := by
    have a : 3*k ≤ c*(c+2) := by
      linarith only [pl2,mul_le_mul_of_nonneg_right (show c+2 ≤ d by omega) (show 0 ≤ k-c by omega)]
    by_contra! f
    by_cases l : 2 ≤ c
    · linarith only [bad,a,mul_nonneg (show 0 ≤ c-2 by omega) (show 0 ≤ 8-c by omega),l]
    · have : c=1 := by omega
      subst c; omega
  have du : 3*d ≤ 4*c := by
    apply le_of_mul_le_mul_right _ (show 0 < k-c by omega)
    linarith only [pl2,mul_nonneg cp.le (show 0 ≤ k-4*c+4 by omega),bad,big]
  have hp : 2*p ≤ k := by omega
  have pc : p*c ≤ 4*p+4*c*(p-q) := by
    apply le_of_mul_le_mul_right _ (show 0 < k-p by omega)
    linarith only [row,mul_nonneg (mul_pos (show 0 < p by omega) cp).le
      (show 0 ≤ 2*m-p-k by omega),mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ k-2*p by omega)]
  have ku : k < 5*c := by
    by_contra! f
    have a : 4*d ≤ 5*(c-1) := by
      apply le_of_mul_le_mul_right _ (show 0 < k-c by omega)
      linarith only [pl2,mul_nonneg (show 0 ≤ c-1 by omega) (show 0 ≤ k-5*c by omega)]
    linarith only [pc,mul_nonneg (show 0 ≤ p-c by omega) (show 0 ≤ c-4 by omega),
      mul_nonneg cp.le (show 0 ≤ c-9-4*(p-q) by omega),cp]
  have ts : s ≤ t := by
    by_contra! f
    rw [show s-2*h-t = -1 by omega,mul_neg_one] at ca
    omega
  have cr : 2*c*k*(t-s+2-2*h)+4*(k+c*s)*c+4*c*(p-c)*(k-2*q)+
      2*c*(k-2*c)*q+(q-b)*(k-2*p)^2 ≤ 0 := by
    have a := congrArg (fun x : ℤ => c*k*x) ct
    unfold s b
    linarith only [cross,a]
  have sq : (k-2*p)^2 ≤ 9*c^2 := by
    linarith only [mul_nonneg (show 0 ≤ 3*c-(k-2*p) by omega) (show 0 ≤ 3*c+(k-2*p) by omega)]
  have tail : 0 < 4*(k+c*s)*c+(q-b)*(k-2*p)^2 := by
    linarith only [mul_nonneg (show 0 ≤ 2*(q-b)+c by omega) (sq_nonneg (k-2*p)),
      mul_le_mul_of_nonneg_left sq cp.le,
      mul_nonneg (sq_nonneg c) (show 0 ≤ 3*s-4*c+6 by omega),
      mul_pos cp (show 0 < k-2*c by omega),mul_pos cp (sq_pos_of_pos cp)]
  linarith only [cr,tail,mul_nonneg (mul_pos cp kp).le (show 0 ≤ t-s+2-2*h by omega),
    mul_nonneg (mul_nonneg cp.le (show 0 ≤ p-c by omega)) (show 0 ≤ k-2*q by omega),
    mul_nonneg (mul_nonneg cp.le (show 0 ≤ k-2*c by omega)) (show 0 ≤ q by omega)]

variable {G : SplitGraph} {c : ℤ} {x : ℕ} {F P : List Block}

theorem before_forest (mi : Minimal c G) (old : Legal G x (F++P))
    (pr : Protected G x P) (opt : Optimal G F) :
    num (G.N x) ≤ num G.I-1 ∧
    ((∀ i ∈ G.I, deg G G.K i ≤ num G.I-1) →
      Before c (num G.K) (num G.I) P.length (num (G.K \ outer G F))
        (num (layer G F 0)) (num (layer G F 2))) := by
  have hall := strict_hall mi.1 mi.2.1
  obtain ⟨kmin,_,mmax'⟩ := lower_bounds mi.1 mi.2.1
  let A := outer G F
  let B := G.K \ A
  let Q := layer G F 0
  let C := layer G F 1
  let T := layer G F 2
  let E := endRows G F
  let k := num G.K
  let m := num G.I
  let h : ℤ := P.length
  let r : ℤ := F.length
  let e := num A
  let p := num B
  let q := num Q
  let t := num T
  have s := mi.1
  have nt := mi.2.1
  have ct : Cut G A B Q := cut_data old pr nt
  have all := full mi hall old pr opt
  have ee : num E = 2*r := end_card old pr nt all
  have fl : h=0 ∨ h=1 := by
    rcases pr with ⟨a,_⟩|⟨D,a,_⟩ <;> simp [h,a]
  have pk : p = k-e := num_sub ct.ak
  have cts := counts old pr nt
  dsimp only at cts
  rw [← layer_num,← layer_num,← layer_num,← outer_num] at cts
  obtain ⟨_,fr,cn,mc,ec⟩ := cts
  change r = k-m+2-h at fr
  change num C = 2*(k-e-q+2-h) at cn
  change m = q+2*(k-e-q+2-h)+t at mc
  change e = k-e-q+2-h+t+r at ec
  rw [← pk] at cn mc ec
  have mmax : m ≤ k-1 := mmax'
  have rp : 2 ≤ r := by omega
  have ea : E ⊆ A := end_sub
  have ep : 1 ≤ e := by
    have a : num E ≤ e := Int.ofNat_le.mpr (Finset.card_le_card ea)
    omega
  have qi : x ∈ Q := x_layer old pr nt
  have qp : 1 ≤ q := by
    have a := Finset.card_pos.mpr (show Q.Nonempty from ⟨_,qi⟩)
    unfold q num; omega
  have tn : 0 ≤ t := by unfold t num; omega
  have pb : B ⊂ G.K := by
    refine ⟨ct.bsub,?_⟩
    intro opp
    have qk : k ≤ p := Int.ofNat_le.mpr (Finset.card_le_card opp)
    omega
  have ql : q ≤ p-1 := by
    have a := hall Q ct.qi ⟨x,qi⟩ B pb (fun y hy => base_neighbors ct hy)
    unfold q p num
    omega
  have cp : c ≤ p := by
    have z := s.2.2.1 x (ct.qi qi)
    have b := Finset.card_le_card (base_neighbors ct qi)
    unfold p num
    omega
  constructor
  · have b : num (G.N x) ≤ p := size_mono (base_neighbors ct qi)
    change _ ≤ m-1
    omega
  intro du
  have ci : C ⊆ G.I := Finset.filter_subset _ _
  have ca := cap_all s (Finset.Subset.trans ea ct.ak) ci
    (show T ⊆ G.I from Finset.filter_subset _ _) (cap_total_edges old pr nt)
  rw [ee,cn,fr] at ca
  have ck : k-p=e := by omega
  refine ⟨kmin,mmax',fl,cp,show p ≤ k-1 by omega,qp,ql,mc,ca.1,plot s du,?_,?_⟩
  · change (m-q)*(4*c*(k-c)-(k-p-p)^2) ≤
      4*max 0 (c-(k-m)-1)*(k+c*(k-m))+8*c*(k-p)*(p-q)
    rw [ck]
    exact cross s du ct
  · change p*c*m ≤ p*((c+1)*p+(k-p))+2*c*(k-p)*(p-q)
    rw [ck]
    exact rows s ct

theorem sp_range (mi : Minimal c G) : SpRange G c := by
  obtain ⟨a,b,d⟩ := lower_bounds mi.1 mi.2.1
  have f : G.I.card < G.K.card := by unfold num at d; omega
  have du : ∀ i ∈ G.I, num (G.N i) ≤ num G.I-1 := by
    intro i hi
    obtain ⟨F,P,old,pr,opt⟩ := extremal mi hi (by omega)
    exact (before_forest mi old pr opt).1
  refine ⟨a,?_,b,d,du⟩
  have cp := mi.1.1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < G.I.card by unfold num at b; omega)
  obtain ⟨F,P,old,pr,opt⟩ := extremal mi hx (by omega)
  exact upper_range cp ((before_forest mi old pr opt).2 (by
    intro i hi; rw [deg_card]; exact du i hi))

end Split199

