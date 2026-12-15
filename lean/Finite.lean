import A
namespace Split199
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

def sweep (lo hi : ℤ) (f : ℤ → Bool) : Bool :=
  (List.range (hi+1-lo).toNat).all fun i => f (lo + i)

private theorem take_at {lo hi i : ℤ} {f : ℤ → Bool} (h : sweep lo hi f = true)
    (l : lo ≤ i) (u : i ≤ hi) : f i = true := by
  have t := List.all_eq_true.mp h (i-lo).toNat (List.mem_range.mpr (by omega))
  change f (lo + ↑(i-lo).toNat) = true at t
  rwa [show lo + ↑(i-lo).toNat = i by omega] at t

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

private theorem checked : sweep 3 11 checkC = true := by decide +kernel

theorem no_admissible_tuple_small (c k m h p q t : ℤ) (hc : 3 ≤ c) (hc' : c ≤ 11)
    (T : Admissible c k m h p q t) : False := by
  rcases T with ⟨k1,k2,m1,m2,hf,p1,p2,q1,q2,t1,ct,cap,tot,spec,plot,cross,row⟩
  have ok := take_at (take_at (take_at checked hc hc') k1 k2) m1 m2
  rw [if_pos plot] at ok
  have okh := take_at ok (by omega : 0 ≤ h) (by omega)
  have okp := take_at okh p1 (by omega)
  have okq := take_at okp (by omega : max 1 (2*p+4-2*h-m) ≤ q) q2
  try dsimp only at okq
  rw [show m-q-2*(p-q+2-h)=t by omega] at okq
  exact of_decide_eq_true okq ⟨cap,tot,spec,row,cross⟩
end Split199
