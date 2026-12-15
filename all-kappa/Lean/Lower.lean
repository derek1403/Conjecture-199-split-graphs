import Hall
namespace Split199
open Finset
set_option maxHeartbeats 3500000
variable {G : SplitGraph} {c : ℤ}

theorem lower_range (s : ClassS G c) (nt : ¬Traceable G) :
    2*c+1 ≤ num G.K ∧ c+2 ≤ num G.I := by
  obtain ⟨H,e,closed,i,hi,v,hv,no⟩ := missing s nt
  let holes := (G.I ×ˢ G.K).filter (fun p => H.edge p.1 p.2 ≠ true)
  obtain ⟨⟨x,u⟩,mem,mx⟩ := exists_max_image holes
    (fun p => deg H G.K p.1 + row H G.I p.2)
    ⟨(i,v),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hv⟩,no⟩⟩
  obtain ⟨z,miss⟩ := mem_filter.mp mem
  obtain ⟨xi,uk⟩ := mem_product.mp z
  let U := G.K.filter (fun w => H.edge x w)
  let M := row H G.I u
  let r := num U
  let k := num G.K
  let m := num G.I
  have sub : U ⊆ G.K := filter_subset _ _
  have rd : deg H G.K x = r := deg_card
  have cr : c ≤ r := ((degree_lower s xi).trans (dmono e _ _)).trans_eq rd
  have rm : r+M ≤ m-1 := by rw [← rd]; exact closed x xi u uk miss
  have cp : 0 < c := s.1
  have out : ∀ w ∈ G.K \ U, row G G.I w ≤ M := by
    intro w hw
    obtain ⟨wk,wn⟩ := mem_sdiff.mp hw
    have b : deg H G.K x + row H G.I w ≤ deg H G.K x + M :=
      mx (x,w) (mem_filter.mpr ⟨mem_product.mpr ⟨xi,wk⟩,fun t => wn (mem_filter.mpr ⟨wk,t⟩)⟩)
    exact (rmono e _ _).trans (by omega)
  have inc : c*m ≤ (∑ w ∈ G.K \ U, row G G.I w) + ∑ w ∈ U, row G G.I w := by
    rw [sum_sdiff sub]; exact incidence_bound s Subset.rfl
  have ext := bound out
  rw [num_sub sub] at ext
  change _ ≤ (k-r)*M at ext
  have mp : 1 ≤ M := by
    by_contra! bad
    have nonneg : 0 ≤ M := by unfold M; rw [row_card]; unfold num; omega
    have mz : M = 0 := by omega
    have empty : ∀ j ∈ G.I, G.edge j u ≠ true := by
      intro j hj t
      have p := card_pos.mpr (show (G.I.filter (fun a => H.edge a u)).Nonempty from
        ⟨j,mem_filter.mpr ⟨hj,e _ _ t⟩⟩)
      unfold M at mz; rw [row_card] at mz; unfold num at mz; omega
    have ub := bound (S:=U) (fun w hw => (away s Subset.rfl (sub hw) uk empty).1)
    change _ ≤ r*c at ub
    rw [mz,mul_zero] at ext
    linarith only [inc,ext,ub,mul_lt_mul_of_pos_left (show r < m by omega) cp]
  refine ⟨?_,by change c+2 ≤ m; omega⟩
  change 2*c+1 ≤ k
  by_contra! bad
  have den : 2*m ≤ 2*c+k+1 := (density s).2
  have ub : ∀ w ∈ U, row G G.I w ≤ c+1 := fun w hw => row_upper s (sub hw)
  have eq : r*(c+1) ≤ ∑ w ∈ U, row G G.I w := by
    have a := mul_nonneg (show 0 ≤ m-1-M-r by omega) (show 0 ≤ c+1-M by omega)
    have b := mul_nonneg (show 0 ≤ M-1 by omega) (show 0 ≤ m-1-c-M by omega)
    have d := mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ 2*c-k by omega)
    linarith only [inc,ext,a,b,d]
  have allU : ∀ j ∈ G.I, U ⊆ G.K.filter (fun w => H.edge j w) := by
    intro j hj w hw
    refine mem_filter.mpr ⟨sub hw,?_⟩
    by_contra fail
    have a := closed j hj w (sub hw) fail
    have b := (degree_lower s hj).trans (dmono e _ _)
    have d := rmono e G.I w
    rw [sharp ub eq hw] at d
    change _ ≤ m-1 at a
    omega
  let R := G.I.filter (fun j => H.edge j u)
  have ri : R ⊆ G.I := filter_subset _ _
  have sz : num (G.I \ R) = m-M := by rw [num_sub ri]; unfold M; rw [row_card]
  have sn : (G.I \ R).Nonempty := ⟨x,mem_sdiff.mpr ⟨xi,fun h => miss (mem_filter.mp h).2⟩⟩
  have proper : U ⊂ G.K := ⟨sub,fun f => miss (mem_filter.mp (f uk)).2⟩
  have h := strict_hall s nt _ sdiff_subset sn U proper (by
    intro j hj
    obtain ⟨ji,jn⟩ := mem_sdiff.mp hj
    have b : deg H G.K j + M ≤ deg H G.K x + M :=
      mx (j,u) (mem_filter.mpr ⟨mem_product.mpr ⟨ji,uk⟩,fun t => jn (mem_filter.mpr ⟨ji,t⟩)⟩)
    rw [rd,deg_card] at b
    have same := eq_of_subset_of_card_le (allU j ji) (by unfold r num at b; omega)
    rw [same]
    exact fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,e _ _ (mem_filter.mp hw).2⟩)
  have h : num (G.I \ R) < num U := by unfold num; exact_mod_cast h
  change num (G.I \ R) < r at h
  omega

theorem lower_bounds (s : ClassS G c) (nt : ¬Traceable G) :
    2*c+1 ≤ num G.K ∧ c+2 ≤ num G.I ∧ num G.I ≤ num G.K-1 := by
  obtain ⟨lo,mi⟩ := lower_range s nt
  refine ⟨lo,mi,?_⟩
  by_contra! bad
  have den := (density s).2
  have eq : num G.I = num G.K := by omega
  have k : num G.K = 2*c+1 := by omega
  have ub : ∀ u ∈ G.K, row G G.I u ≤ c+1 := fun u hu => row_upper s hu
  have tight : num G.K*(c+1) ≤ ∑ w ∈ G.K, row G G.I w := by
    have h := lower (S:=G.I) (c:=c*num G.K)
      (f:=fun i => c*deg G G.K i + deg G G.K i*(num G.K-deg G G.K i)) (by
        intro i hi
        have d : deg G G.K i ≤ num G.K := by rw [deg_card]; exact size_mono (filter_subset _ _)
        linarith only [mul_nonneg (sub_nonneg.mpr (degree_lower s hi)) (sub_nonneg.mpr d)])
    rw [sum_add_distrib,← mul_sum,sum_rows] at h
    have cp : 0 < c := s.1

    have p := plot_sum s
    rw [eq,k] at h
    rw [k] at p ⊢
    apply le_of_mul_le_mul_left _ cp
    linarith only [p,h]
  obtain ⟨H,e,cl,i,hi,u,hu,no⟩ := missing s nt
  have r := rmono e G.I u
  rw [sharp ub tight hu] at r
  have d := (degree_lower s hi).trans (dmono e _ _)
  have := cl i hi u hu no
  omega
end Split199

