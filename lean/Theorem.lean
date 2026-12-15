import Main
namespace Split199
open Finset
set_option maxHeartbeats 1500000

/-- A labelling constant on every edge is constant on the induced vertex set.
The labels are propositions, so this is precisely the no-separating-cut
definition of connectivity. Upper-case arguments index the two sides. -/
def ConnectedOn (G : SplitGraph) (K I : Finset ℕ) : Prop :=
  ∀ f g : ℕ → Prop,
    (∀ u ∈ K, ∀ v ∈ K, f u ↔ f v) →
    (∀ u ∈ K, ∀ i ∈ I, G.edge i u = true → (f u ↔ g i)) →
    ∃ b : Prop, (∀ u ∈ K, f u ↔ b) ∧ (∀ i ∈ I, g i ↔ b)

def CutCost (G : SplitGraph) (d : ℤ) : Prop :=
  ∃ K ⊆ G.K, ∃ I ⊆ G.I,
    d = num G.K + num G.I - num K - num I ∧
    (num K + num I ≤ 1 ∨ ¬ConnectedOn G K I)

def Connectivity (G : SplitGraph) (c : ℤ) :=
  CutCost G c ∧ ∀ d, CutCost G d → c ≤ d

/-- Induced trees generated from one vertex by adjoining vertices
having exactly one neighbour in the previous induced subgraph. -/
inductive InducedTree (G : SplitGraph) : Finset ℕ → Finset ℕ → Prop
  | clique (u : ℕ) : InducedTree G {u} ∅
  | point (i : ℕ) : InducedTree G ∅ {i}
  | addK {K I : Finset ℕ} {u : ℕ} : InducedTree G K I → u ∉ K →
      K.card + (I.filter (fun i => G.edge i u)).card = 1 → InducedTree G (insert u K) I
  | addI {K I : Finset ℕ} {i : ℕ} : InducedTree G K I → i ∉ I →
      (K.filter (fun u => G.edge i u)).card = 1 → InducedTree G K (insert i I)

def TreeBound (G : SplitGraph) (c : ℤ) : Prop :=
  ∀ K ⊆ G.K, ∀ I ⊆ G.I, InducedTree G K I → num K + num I ≤ c+2

variable {G : SplitGraph} {c : ℤ}
theorem point_min_degree (conn : Connectivity G c) {i : ℕ} (hi : i ∈ G.I) :
    c ≤ num (G.N i) := by
  apply conn.2
  have sub : G.N i ⊆ G.K := filter_subset _ _
  refine ⟨G.K \ G.N i,sdiff_subset,G.I,Subset.refl _,?_,?_⟩
  · rw [num_sub sub]; omega
  by_cases t : num (G.K \ G.N i)+num G.I ≤ 1
  · exact Or.inl t
  right
  intro con
  obtain ⟨b,hk,hm⟩ := con (fun _ => False) (fun j => j=i)
    (fun _ _ _ _ => Iff.rfl) (by
      intro u hu j _ e
      have ne : j ≠ i := by
        rintro rfl
        exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,e⟩)
      exact iff_of_false id ne)
  have hb := (hm i hi).mp rfl
  have a : G.K \ G.N i = ∅ := eq_empty_iff_forall_notMem.mpr fun u h => (hk u h).mpr hb
  have j : G.I ⊆ {i} := fun y hy => mem_singleton.mpr ((hm y hy).mpr hb)
  have w := card_le_card j
  rw [card_singleton] at w
  rw [a] at t
  unfold num at t
  simp at t
  omega

theorem leaf_family {K I : Finset ℕ} (base : InducedTree G K ∅)
    (adj : ∀ i ∈ I, (K.filter (fun u => G.edge i u)).card=1) :
    InducedTree G K I := by
  induction I using Finset.induction_on with
  | empty => exact base
  | @insert i S h ih =>
    exact .addI (ih fun y m => adj y (mem_insert_of_mem m)) h (adj i (mem_insert_self _ _))

theorem translate (hc : 1 ≤ c) (k : G.K.Nonempty) (conn : Connectivity G c)
    (tr : TreeBound G c) : ClassS G c := by
  refine ⟨hc,k,fun _ hi => point_min_degree conn hi,?_,?_⟩
  · intro u hu
    have star : InducedTree G {u} (G.R u) := by
      apply leaf_family (.clique u)
      intro i h
      apply card_eq_one.mpr
      refine ⟨u,?_⟩
      ext w
      rw [mem_filter,mem_singleton]
      exact ⟨And.left,fun e => ⟨e,by subst w; exact (mem_filter.mp h).2⟩⟩
    have b := tr _ (singleton_subset_iff.mpr hu) _ (filter_subset _ _) star
    simp [num,SplitGraph.R] at b ⊢
    omega
  · intro u hu v hv
    by_cases e : u=v
    · subst v; simp; omega
    let S := (G.R u \ G.R v) ∪ (G.R v \ G.R u)
    have sub : S ⊆ G.I := by
      intro i m
      rcases mem_union.mp m with h|h <;> exact (mem_filter.mp (mem_sdiff.mp h).1).1
    have uv : InducedTree G {u,v} S := by
      apply leaf_family
      · exact .addK (.clique v) (by simp [e]) (by simp)
      intro i h
      have m := sub h
      simp only [S,SplitGraph.R,mem_union,mem_sdiff,mem_filter,m,true_and] at h
      apply card_eq_one.mpr
      rcases h with ⟨a,b⟩|⟨a,b⟩
      · refine ⟨u,?_⟩
        ext w
        by_cases f : w=u
        · simp [f,a]
        · by_cases z : w=v <;> simp [f,z,b,Ne.symm e]
      · refine ⟨v,?_⟩
        ext w
        by_cases f : w=v
        · simp [f,a]
        · by_cases z : w=u <;> simp [e,z,f,b]
    have subk : ({u,v} : Finset ℕ) ⊆ G.K := by
      intro a ma
      simp at ma
      rcases ma with rfl|rfl
      · exact hu
      · exact hv
    have b := tr {u,v} subk S sub uv
    simp [num,e] at b
    change (S.card : ℤ) ≤ c
    omega

/-- The class reductions and the low-connectivity input are explicit arguments. -/
theorem wow199_split_of_inputs
    (range_input : ∀ d : ℤ, 3 ≤ d → ∀ H, Minimal d H → SpRange H d)
    (hall_input : ∀ d : ℤ, 3 ≤ d → ∀ H, Minimal d H → StrictHall H)
    (low_input : ∀ H : SplitGraph, ∀ d : ℤ, 1 ≤ d → d ≤ 2 →
      H.K.Nonempty → ConnectedOn H H.K H.I → Connectivity H d → TreeBound H d → Traceable H)
    (G : SplitGraph) (c : ℤ) (hc : 1 ≤ c) (k : G.K.Nonempty)
    (connected : ConnectedOn G G.K G.I) (conn : Connectivity G c)
    (tr : TreeBound G c) : Traceable G := by
  by_cases h : 3 ≤ c
  · exact traceable_class c h (range_input c h) (hall_input c h) G (translate hc k conn tr)
  · exact low_input G c hc (by omega) k connected conn tr


end Split199


