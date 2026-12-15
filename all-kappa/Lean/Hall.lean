import Closure
namespace Split199
open Finset
set_option maxHeartbeats 2500000
variable {G H : SplitGraph} {c : ℤ} {A S : Finset ℕ} {i u v : ℕ}

theorem size_mono (h : S ⊆ A) : num S ≤ num A := by
  unfold num; exact_mod_cast card_le_card h

theorem density (s : ClassS G c) :
    c*num G.I ≤ num G.K*(c+1) ∧ 2*num G.I ≤ 2*c+num G.K+1 := by
  have b := bound (fun u hu => row_upper s hu)
  refine ⟨(incidence_bound s Subset.rfl).trans b,?_⟩
  have h := lower (S:=G.I) (c:=c*num G.K)
    (f:=fun i => c*deg G G.K i + deg G G.K i*(num G.K-deg G G.K i)) (by
      intro i hi
      have d : deg G G.K i ≤ num G.K := by rw [deg_card]; exact size_mono (filter_subset _ _)
      linarith only [mul_nonneg (sub_nonneg.mpr (degree_lower s hi)) (sub_nonneg.mpr d)])
  rw [sum_add_distrib,← mul_sum,sum_rows] at h
  have cp : 0 < c := s.1
  have kp : 0 < num G.K := by unfold num; exact_mod_cast card_pos.mpr s.2.1
  apply le_of_mul_le_mul_left _ (mul_pos cp kp)
  linarith only [h,plot_sum s,mul_le_mul_of_nonneg_left b cp.le]

theorem missing (s : ClassS G c) (nt : ¬ Traceable G) :
    ∃ H : SplitGraph, (∀ i u, G.edge i u = true → H.edge i u = true) ∧
      (∀ i ∈ G.I, ∀ u ∈ G.K, H.edge i u ≠ true →
        deg H G.K i + row H G.I u ≤ num G.I-1) ∧
      (∃ i ∈ G.I, ∃ u ∈ G.K, H.edge i u ≠ true) := by
  obtain ⟨H,⟨k,m,e⟩,b,d⟩ := close_exists nt
  unfold ClosedG at d
  rw [k,m] at d
  refine ⟨H,e,d,?_⟩
  by_contra! no
  apply b
  apply complete_trace
  · rw [k,m]
    obtain ⟨h,t⟩ := density s
    by_contra! f
    have a : num G.K+2 ≤ num G.I := by omega
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ c by have := s.1; omega),h,t,a]
  · rwa [k,m]

theorem dmono (e : ∀ i u, G.edge i u = true → H.edge i u = true) (A : Finset ℕ) (i : ℕ) :
    deg G A i ≤ deg H A i := by
  rw [deg_card,deg_card]
  exact size_mono (fun v h => mem_filter.mpr ⟨(mem_filter.mp h).1,e _ _ (mem_filter.mp h).2⟩)

theorem rmono (e : ∀ i u, G.edge i u = true → H.edge i u = true) (A : Finset ℕ) (u : ℕ) :
    row G A u ≤ row H A u := by
  rw [row_card,row_card]
  exact size_mono (fun v h => mem_filter.mpr ⟨(mem_filter.mp h).1,e _ _ (mem_filter.mp h).2⟩)

theorem sharp {f : ℕ → ℤ} (h : ∀ i ∈ S, f i ≤ c) (b : num S*c ≤ ∑ i ∈ S, f i)
    (hi : i ∈ S) : f i = c := by
  refine (h i hi).eq_or_lt.resolve_right (fun lt => ?_)
  have z := sum_lt_sum h ⟨i,hi,lt⟩
  exact b.not_gt (by simpa [num] using z)

theorem away (s : ClassS G c) (ss : S ⊆ G.I) (hu : u ∈ G.K) (hv : v ∈ G.K)
    (zero : ∀ i ∈ S, G.edge i v ≠ true) :
    row G S u ≤ c ∧ (row G S u = c → ∀ j ∈ G.I \ S, G.edge j u = G.edge j v) := by
  let D := (G.R u \ G.R v) ∪ (G.R v \ G.R u)
  have b : num D ≤ c := s.2.2.2.2 u hu v hv
  let F := S.filter (fun i => G.edge i u)
  have sub : F ⊆ D := by
    intro i h
    obtain ⟨a,t⟩ := mem_filter.mp h
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ss a,t⟩,fun e => zero i a (mem_filter.mp e).2⟩)
  rw [row_card]
  refine ⟨(size_mono sub).trans b,?_⟩
  intro eq j hj
  have same := eq_of_subset_of_card_le sub (by change num F = c at eq; unfold num at eq b; omega)
  obtain ⟨ji,js⟩ := mem_sdiff.mp hj
  have nn : j ∉ D := by rw [← same]; simp [F,js]
  simp only [D,SplitGraph.R,mem_union,mem_sdiff,mem_filter,ji,true_and] at nn
  revert nn; cases G.edge j u <;> cases G.edge j v <;> simp

theorem small_square (s : ClassS G c) (ss : S ⊆ G.I) (ak : A ⊆ G.K)
    (sz : num S = num A) (pos : 0 < num A) (reg : ∀ i ∈ S, deg G A i = c) :
    num A < 2*c := by
  have h : ∀ u ∈ A, (∑ v ∈ A, ∑ i ∈ S, diff G u v i) ≤ (num A-1)*c := by
    intro u hu
    rw [← add_sum_erase _ _ hu]
    have b := bound (c:=c) (S:=A.erase u) (f:=fun v => ∑ i ∈ S, diff G u v i) (by
      intro v hv
      apply le_trans _ (diff_upper s (ak hu) (ak (mem_erase.mp hv).2))
      apply sum_le_sum_of_subset_of_nonneg ss
      intro i _ _
      unfold diff bit
      cases G.edge i u <;> cases G.edge i v <;> decide)
    rw [show num (A.erase u) = num A-1 by unfold num at *; rw [card_erase_of_mem hu]; omega] at b
    simpa [diff_self] using b
  have z := bound h
  rw [pair_count] at z
  have p := lower (S:=S) (c:=2*num A*c-2*c*c)
    (f:=fun i => num A*deg G A i+num A*deg G A i-2*deg G A i*deg G A i)
    (fun i hi => by rw [reg i hi]; exact le_of_eq (by ring))
  rw [sz] at p
  apply lt_of_mul_lt_mul_left _ (mul_pos pos (show 0 < c from s.1)).le
  linarith only [p,z,mul_pos pos (show 0 < c from s.1)]

theorem strict_hall (s : ClassS G c) (nt : ¬ Traceable G) : StrictHall G := by
  intro S ss sn A ak nb
  by_contra! bad
  obtain ⟨w,wk,wa⟩ := exists_of_ssubset ak
  have zero : ∀ v ∈ G.K, v ∉ A → ∀ i ∈ S, G.edge i v ≠ true :=
    fun v vk va i hi t => va (nb i hi (mem_filter.mpr ⟨vk,t⟩))
  have ru : ∀ u ∈ A, row G S u ≤ c :=
    fun u hu => (away s ss (ak.1 hu) wk (zero w wk wa)).1
  have dl : ∀ i ∈ S, c ≤ deg G A i := by
    intro i hi
    rw [deg_card]
    refine (s.2.2.1 i (ss hi)).trans ?_
    exact size_mono (S:=G.N i) (fun u h => mem_filter.mpr ⟨nb i hi h,(mem_filter.mp h).2⟩)
  have b := lower dl
  rw [sum_rows] at b
  have t := bound ru
  have cp : 0 < c := s.1
  have sz : num S = num A := le_antisymm (le_of_mul_le_mul_right (b.trans t) cp) (by unfold num; omega)
  have pos : 0 < num A := by rw [← sz]; unfold num; exact_mod_cast card_pos.mpr sn
  have reg : ∀ i ∈ S, deg G A i = c := by
    intro i hi
    have f := sharp (f:=fun i => -deg G A i) (c:= -c) (S:=S)
      (fun j hj => neg_le_neg (dl j hj)) (by rw [sum_neg_distrib,sum_rows,sz,mul_neg]; exact neg_le_neg t) hi
    omega
  have small := small_square s ss ak.1 sz pos reg
  rw [sz] at b
  have sat : ∀ u ∈ A, row G S u = c := fun _ hu => sharp ru b hu
  obtain ⟨v,va⟩ := card_pos.mp (show 0 < A.card by unfold num at pos; omega)
  have flat : ∀ u ∈ G.K, ∀ j ∈ G.I \ S, G.edge j u = G.edge j w := by
    intro u uk j hj
    by_cases ua : u ∈ A
    · exact (away s ss uk wk (zero w wk wa)).2 (sat u ua) j hj
    · exact ((away s ss (ak.1 va) uk (zero u uk ua)).2 (sat v va) j hj).symm.trans
        ((away s ss (ak.1 va) wk (zero w wk wa)).2 (sat v va) j hj)
  have uni : ∀ u ∈ G.K, ∀ j ∈ G.I \ S, G.edge j u = true := by
    intro u uk j hj
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (G.N j).card by
      have := s.2.2.1 j (mem_sdiff.mp hj).1; omega)
    obtain ⟨rk,re⟩ := mem_filter.mp hr
    exact (flat u uk j hj).trans ((flat r rk j hj).symm.trans re)
  have total : num G.I-num S+c ≤ c+1 := by
    apply le_trans _ (row_upper s (ak.1 va))
    have eq : row G (G.I \ S) v + row G S v = row G G.I v := sum_sdiff ss
    have d : num (G.I \ S) ≤ row G (G.I \ S) v := by
      rw [row_card]; exact size_mono fun j h => mem_filter.mpr ⟨h,uni v (ak.1 va) j h⟩
    rw [num_sub ss] at d
    linarith only [d,eq,sat v va]
  obtain ⟨H,e,closed,i,hi,u,hu,miss⟩ := missing s nt
  have fullA : A ⊆ G.K.filter (fun r => H.edge i r) := by
    intro r hr
    refine mem_filter.mpr ⟨ak.1 hr,?_⟩
    by_contra no
    have le : row G S r ≤ row H G.I r := by
      rw [row_card,row_card]
      exact size_mono fun j h => mem_filter.mpr ⟨ss (mem_filter.mp h).1,e j r (mem_filter.mp h).2⟩
    have := closed i hi r (ak.1 hr) no
    have := (degree_lower s hi).trans (dmono e G.K i)
    rw [sat r hr] at le
    omega
  have rr : num (G.I \ S) ≤ row H G.I u := by
    rw [row_card]
    exact size_mono fun j h => mem_filter.mpr ⟨(mem_sdiff.mp h).1,e j u (uni u hu j h)⟩
  rw [num_sub ss] at rr
  have z := closed i hi u hu miss
  rw [deg_card] at z
  have := size_mono fullA
  omega

