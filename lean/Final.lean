import Upper
namespace Split199

theorem low_class (c : ℤ) (hc : c ≤ 2) (G : SplitGraph) (s : ClassS G c) : Traceable G := by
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
  have a := sp_range mi
  have lo := a.kmin
  have hi := a.kmax
  omega

theorem low_connectivity (G : SplitGraph) (c : ℤ) (hc : 1 ≤ c) (low : c ≤ 2)
    (k : G.K.Nonempty) (_connected : ConnectedOn G G.K G.I) (conn : Connectivity G c)
    (tr : TreeBound G c) : Traceable G :=
  low_class c low G (translate hc k conn tr)

theorem wow199_split
    (G : SplitGraph) (c : ℤ) (hc : 1 ≤ c) (k : G.K.Nonempty)
    (connected : ConnectedOn G G.K G.I) (conn : Connectivity G c)
    (tr : TreeBound G c) : Traceable G :=
  wow199_split_of_inputs (fun _ _ _ mi => sp_range mi)
    (fun _ _ _ mi => strict_hall mi.1 mi.2.1) low_connectivity G c hc k connected conn tr

end Split199

