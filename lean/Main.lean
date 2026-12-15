import Initial
import Ends
namespace Split199
open List
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {G : SplitGraph} {c : ℤ} {x : ℕ} {F P : List Block}

/-- The numerical parts of sp-range actually invoked. -/
structure SpRange (G : SplitGraph) (c : ℤ) : Prop where
  kmin : 2*c+1 ≤ num G.K
  kmax : num G.K ≤ 4*c-5
  mmin : c+2 ≤ num G.I
  mmax : num G.I ≤ num G.K-1
  dmax : ∀ y ∈ G.I, num (G.N y) ≤ num G.I-1

theorem data_of_forest (_hc : 3 ≤ c) (mi : Minimal c G) (hall : StrictHall G)
    (sp : SpRange G c) (old : Legal G x (F++P)) (pr : Protected G x P) (opt : Optimal G F) :
    Admissible c (num G.K) (num G.I) P.length (num (G.K \ outer G F))
      (num (layer G F 0)) (num (layer G F 2)) := by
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
  let n := p-q+2-h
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
  have mmax : m ≤ k-1 := sp.mmax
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
  have du : ∀ i ∈ G.I, deg G G.K i ≤ m-1 := by
    intro i hi
    rw [deg_card]
    exact sp.dmax i hi
  have ci : C ⊆ G.I := Finset.filter_subset _ _
  have ca := cap_all s (Finset.Subset.trans ea ct.ak) ci
    (show T ⊆ G.I from Finset.filter_subset _ _) (cap_total_edges old pr nt)
  rw [ee,cn,fr] at ca
  have ck : k-p=e := by omega
  have nn : 2 ≤ n := by unfold n; omega
  have special : h=1 → p=c → k-m+2-h ≤ t := by
    intro h1 pe
    have ne : C.Nonempty := by
      have ge : 0 < num C := by change num C = 2*n at cn; omega
      exact Finset.card_pos.mp (by unfold num at ge; omega)
    obtain ⟨v,vb,miss⟩ := protected_end old pr nt s (by unfold h at h1; omega) pe ne
    have dis : ∀ i ∈ Q, i ∉ C := by
      intro i a b
      have a0 : mass i (mark G F) F = 0 := (Finset.mem_filter.mp a).2
      have a1 : mass i (mark G F) F = 1 := (Finset.mem_filter.mp b).2
      omega
    rw [← fr]
    exact special_count s ct ci dis ea (fun i a => cap_row old (Finset.mem_filter.mp a).2)
      pe vb miss (n:=n) (by unfold n;omega) cn nn qp
      (by change e-num E = n+t-r; change e=n+t+r at ec; omega)
  refine ⟨sp.kmin,sp.kmax,sp.mmin,sp.mmax,fl,cp,show p ≤ k-1 by omega,
    qp,ql,tn,mc,ca.1,ca.2,special,plot s du,?_,?_⟩
  · change (m-q)*(4*c*(k-c)-(k-p-p)^2) ≤
      4*max 0 (c-(k-m)-1)*(k+c*(k-m))+8*c*(k-p)*(p-q)
    rw [ck]
    exact cross s du ct
  · change p*c*m ≤ p*((c+1)*p+(k-p))+2*c*(k-p)*(p-q)
    rw [ck]
    exact rows s ct

theorem minimal_impossible (hc : 3 ≤ c) (mi : Minimal c G)
    (hall : StrictHall G) (sp : SpRange G c) : False := by
  have m := sp.mmin
  have k := sp.mmax
  unfold num at m k
  obtain ⟨x,xi⟩ := Finset.card_pos.mp (show 0 < G.I.card by omega)
  obtain ⟨F,P,old,pr,opt⟩ := extremal mi xi (by omega)
  have tuple := data_of_forest hc mi hall sp old pr opt
  by_cases l : 12 ≤ c
  · exact no_admissible_tuple _ _ _ _ _ _ _ l tuple
  · exact no_admissible_tuple_small _ _ _ _ _ _ _ hc (by omega) tuple

theorem traceable_class (c : ℤ) (hc : 3 ≤ c)
    (range_input : ∀ H, Minimal c H → SpRange H c)
    (hall_input : ∀ H, Minimal c H → StrictHall H)
    (G : SplitGraph) (s : ClassS G c) : Traceable G := by
  classical
  by_contra ht
  have bad : ∃ n, ∃ H, ClassS H c ∧ ¬ Traceable H ∧ H.K.card+H.I.card=n :=
    ⟨_,G,s,ht,rfl⟩
  obtain ⟨H,sh,nh,eq⟩ := Nat.find_spec bad
  have mi : Minimal c H := by
    refine ⟨sh,nh,?_⟩
    intro J sj lt
    by_contra nt
    exact (Nat.find_min' bad ⟨J,sj,nt,rfl⟩).not_gt (lt.trans_eq eq)
  exact minimal_impossible hc mi (hall_input _ mi) (range_input _ mi)

end Split199
