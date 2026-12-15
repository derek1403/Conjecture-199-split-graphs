import Theorem
namespace Split199
open List
set_option maxHeartbeats 2500000
variable {G H : SplitGraph} {a b r t : Vertex} {l p q : List Vertex} {u i : ℕ}

theorem link_symm (h : Link G a b) : Link G b a := by
  cases a <;> cases b <;> exact h

theorem chain_rev (h : l.IsChain (Link G)) : l.reverse.IsChain (Link G) :=
  isChain_reverse.mpr (h.imp fun _ _ e => link_symm e)

theorem chain_cat (h : p.IsChain (Link G)) (g : q.IsChain (Link G))
    (e : p.getLast? = some a) (f : q.head? = some b) (ab : Link G a b) :
    (p++q).IsChain (Link G) := by
  apply h.append g
  simpa [e,f] using ab

theorem cycle_delete (cover : l.Perm (z :: ground G)) (ch : l.IsChain (Link G))
    (front : l.head? = some a) (back : l.getLast? = some b) (edge : Link G b a) :
    Traceable G := by
  obtain ⟨p,q,rfl⟩ := mem_iff_append.mp (cover.mem_iff.mpr mem_cons_self)
  have eq : Perm (q++p) (ground G) := perm_append_comm.trans
    ((perm_cons z).mp (perm_middle.symm.trans cover))
  refine ⟨q++p,eq,?_⟩
  obtain ⟨pl,ql,_⟩ := isChain_append.mp ch
  by_cases e : p = []
  · simpa [e] using ql.tail
  by_cases f : q = []
  · simpa [f] using pl
  refine chain_cat ql.tail pl ?_ ?_ edge
  · simpa [getLast?_append,getLast?_cons_of_ne_nil f,f] using back
  · rwa [head?_append_of_ne_nil _ e] at front

noncomputable def touch (G : SplitGraph) (a b : Vertex) : ℤ := by
  classical
  exact if Link G a b then 1 else 0

theorem touch_bound (G : SplitGraph) (a b : Vertex) : touch G a b ≤ 1 := by
  unfold touch; split <;> omega

def Barrier (G : SplitGraph) (a b : Vertex) (l : List Vertex) :=
  ∀ p q, l = p++q → ∀ r t, p.getLast? = some r → q.head? = some t →
    Link G b r → Link G a t → False

theorem barrier_count (bar : Barrier G a b l) (head : l.head? = some r)
    (last : l.getLast? = some t) :
    score (touch G a) l + score (touch G b) l ≤
      (l.length:ℤ)-1 + touch G a r + touch G b t := by
  induction l generalizing r with
  | nil => simp at head
  | cons x l ih =>
    simp at head
    subst r
    cases l with
    | nil =>
      simp at last
      subst t
      simp [score]
    | cons y l =>
      have no := bar [x] (y::l) rfl x y rfl rfl
      have bound : touch G b x + touch G a y ≤ 1 := by
        unfold touch; split <;> split <;> first | omega | contradiction | exact (no (by assumption) (by assumption)).elim
      have step : Barrier G a b (y::l) := by
        intro p q eq u v e f
        have np : p ≠ [] := by intro z; simp [z] at e
        exact bar (x::p) q (by rw [eq];rfl) u v (by rw [getLast?_cons_of_ne_nil np]; exact e) f
      rw [getLast?_cons_of_ne_nil (by simp)] at last
      have h := ih step (r:=y) rfl last
      simp only [score,map_cons,sum_cons,length_cons,Nat.cast_add,Nat.cast_one] at h ⊢
      omega

theorem barrier_of_nt (nt : ¬Traceable G) (cover : l.Perm (z::ground G))
    (ch : l.IsChain (Link G)) (head : l.head? = some a) (last : l.getLast? = some b) :
    Barrier G a b l := by
  intro p q eq r t h k br at'
  subst l
  have np : p ≠ [] := by intro e; simp [e] at h
  have nq : q ≠ [] := by intro e; simp [e] at k
  rw [head?_append_of_ne_nil _ np] at head
  rw [getLast?_append_of_ne_nil _ nq] at last
  obtain ⟨pl,ql,_⟩ := isChain_append.mp ch
  apply nt
  exact cycle_delete ((Perm.append_left p (reverse_perm q)).trans cover)
    (chain_cat pl (chain_rev ql) h (by simpa using last) (link_symm br))
    (by rwa [head?_append_of_ne_nil _ np]) (by simp [getLast?_append,k]) (link_symm at')

theorem bad_edge (h : IsChain (Link H) l) (g : ¬ IsChain (Link G) l) :
    ∃ p q a b, l=p++a::b::q ∧ Link H a b ∧ ¬ Link G a b := by
  induction l with
  | nil => simp at g
  | cons a l ih =>
    cases l with
    | nil => simp at g
    | cons b t =>
      by_cases e : Link G a b
      · obtain ⟨p,q,c,d,f,z⟩ := ih h.tail (fun x => g (isChain_cons_cons.mpr ⟨e,x⟩))
        exact ⟨a::p,q,c,d,by rw [f];rfl,z⟩
      · exact ⟨[],t,a,b,rfl,(isChain_cons_cons.mp h).1,e⟩

def plus (G : SplitGraph) (i u : ℕ) : SplitGraph :=
  ⟨G.K,G.I, fun j v => decide (j=i ∧ v=u) || G.edge j v⟩

theorem plus_edge (e : Link (plus G i u) a b) (n : ¬ Link G a b) :
    (a=pt i ∧ b=cl (some u)) ∨ (a=cl (some u) ∧ b=pt i) := by
  cases a with
  | inl v =>
    cases b with
    | inl => exact (n trivial).elim
    | inr j =>
      cases v with
      | none => exact (n trivial).elim
      | some v =>
        simp only [Link,Sees,plus,Bool.or_eq_true,decide_eq_true_eq] at e n
        obtain ⟨rfl,rfl⟩ := e.resolve_right n
        exact Or.inr ⟨rfl,rfl⟩
  | inr j =>
    cases b with
    | inr => exact False.elim e
    | inl v =>
      cases v with
      | none => exact (n trivial).elim
      | some v =>
        simp only [Link,Sees,plus,Bool.or_eq_true,decide_eq_true_eq] at e n
        obtain ⟨rfl,rfl⟩ := e.resolve_right n
        exact Or.inl ⟨rfl,rfl⟩

theorem plus_avoid (h : l.IsChain (Link (plus G i u))) (miss : a ∉ l)
    (which : a = pt i ∨ a = cl (some u)) : l.IsChain (Link G) := by
  by_contra fail
  obtain ⟨p,q,x,y,rfl,e,n⟩ := bad_edge h fail
  rcases plus_edge e n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases which with rfl|rfl <;> simp at miss

theorem arc_plus (path : l.Perm (ground G)) (h : l.IsChain (Link (plus G i u)))
    (eq : l = p ++ a::b::q) (e : (a=pt i ∧ b=cl (some u)) ∨ (a=cl (some u) ∧ b=pt i)) :
    ∃ w, Perm w (z::ground G) ∧ IsChain (Link G) w ∧
      w.head?=some a ∧ w.getLast?=some b := by
  subst l
  let L := p++[a]
  let R := b::q
  have zz : p++a::b::q = L++R := by simp [L,R]
  rw [zz] at path h
  have nd := nodup_append.mp (path.nodup_iff.mpr (ground_nd _))
  have split := isChain_append.mp h
  have left := plus_avoid split.1 (a:=b)
    (fun m => nd.2.2 b m b mem_cons_self rfl) (by tauto)
  have right := plus_avoid split.2.1 (a:=a)
    (fun m => nd.2.2 a (by simp [L]) a m rfl) (by tauto)
  have revL := chain_rev left
  have revR := chain_rev right
  refine ⟨L.reverse ++ z :: R.reverse,perm_middle.trans (Perm.cons _
    (((reverse_perm L).append (reverse_perm R)).trans path)),?_,?_,?_⟩
  · apply revL.append (revR.cons (x:=z) (by intro v _;cases v <;> trivial))
    intro v _ w hw
    simp at hw
    subst w
    cases v <;> trivial
  · simp [L]
  · simp [R,getLast?_append,getLast?_cons]

theorem touch_score (G : SplitGraph) (i u : ℕ) :
    score (touch G (pt i)) (z::ground G) = 1 + deg G G.K i ∧
    score (touch G (cl (some u))) (z::ground G) = 1 + num G.K + row G G.I u := by
  classical
  have f : ∀ v, touch G (pt i) (cl (some v)) = bit G v i := by
    intro v; unfold touch bit; simp [pt,cl,Link,Sees]; split <;> simp_all
  have g : ∀ y, touch G (cl (some u)) (pt y) = bit G u y := by
    intro v; unfold touch bit; simp [pt,cl,Link,Sees]; split <;> simp_all
  have zero : ∀ y, touch G (pt i) (pt y) = 0 := fun _ => if_neg id
  have one : ∀ v, touch G (cl (some u)) (cl (some v)) = 1 :=
    fun v => if_pos (show Link G (cl (some u)) (cl (some v)) from trivial)
  have z1 : touch G (pt i) z = 1 := if_pos (show Link G (pt i) z from trivial)
  have z2 : touch G (cl (some u)) z = 1 := if_pos (show Link G (cl (some u)) z from trivial)
  simp only [score,ground,map_cons,sum_cons,map_append,map_map,Function.comp_def,
    sum_append,f,g,zero,one,z1,z2,Finset.sum_map_toList]
  simp [num,deg,row,add_assoc]

theorem closed_edge (nt : ¬ Traceable G) (_miss : G.edge i u ≠ true)
    (yes : Traceable (plus G i u)) : deg G G.K i + row G G.I u ≤ num G.I-1 := by
  obtain ⟨l,p,h⟩ := yes
  change l.Perm (ground G) at p
  obtain ⟨r,q,a,b,eq,e,n⟩ := bad_edge (G:=G) h (fun g => nt ⟨_,p,g⟩)
  have casesAB := plus_edge e n
  obtain ⟨w,pw,ch,fr,bk⟩ := arc_plus p h eq casesAB
  have le := barrier_count (barrier_of_nt nt pw ch fr bk) fr bk
  rw [show score (touch G a) w = score (touch G a) (z::ground G) from (pw.map _).sum_eq,
      show score (touch G b) w = score (touch G b) (z::ground G) from (pw.map _).sum_eq,
      pw.length_eq] at le
  have len : ((z::ground G).length : ℤ) = 1 + num G.K + num G.I := by
    simp [ground,num]; omega
  have self : touch G (pt i) (pt i) = 0 := if_neg id
  have cl1 := touch_bound G (cl (some u)) (cl (some u))
  obtain ⟨f,g⟩ := touch_score G i u
  rcases casesAB with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

def ExtendsG (G H : SplitGraph) : Prop :=
  H.K = G.K ∧ H.I = G.I ∧ ∀ i u, G.edge i u = true → H.edge i u = true

def ClosedG (H : SplitGraph) : Prop :=
  ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u ≠ true →
    deg H H.K i + row H H.I u ≤ num H.I-1

def holes (G : SplitGraph) : Finset (ℕ × ℕ) :=
  (G.I ×ˢ G.K).filter (fun p => G.edge p.1 p.2 ≠ true)

theorem close_exists (nt : ¬Traceable G) :
    ∃ H, ExtendsG G H ∧ ¬ Traceable H ∧ ClosedG H := by
  classical
  have ex : ∃ n, ∃ H, ExtendsG G H ∧ ¬ Traceable H ∧ (holes H).card = n :=
    ⟨_,G,⟨rfl,rfl,fun _ _ h => h⟩,nt,rfl⟩
  obtain ⟨H,e,b,c⟩ := Nat.find_spec ex
  refine ⟨H,e,b,?_⟩
  intro i hi u hu miss
  apply closed_edge b miss
  by_contra fail
  have ext : ExtendsG G (plus H i u) :=
    ⟨e.1,e.2.1,fun j v h => by simp [plus,e.2.2 j v h]⟩
  have lt : holes (plus H i u) ⊂ holes H := by
    constructor
    · intro p hp
      simp [holes,plus] at hp ⊢
      tauto
    · intro h
      have m : (i,u) ∈ holes H := by simp [holes,hi,hu,miss]
      have a := h m
      simp [holes,plus] at a
  exact (Nat.find_min' ex ⟨_,ext,fail,rfl⟩).not_gt ((Finset.card_lt_card lt).trans_eq c)

theorem complete_trace (m : num G.I ≤ num G.K+1)
    (a : ∀ i ∈ G.I, ∀ u ∈ G.K, G.edge i u = true) : Traceable G := by
  suffices aux : ∀ (l : List ℕ) (t : List ℕ), (∀ i ∈ l, i ∈ G.I) → (∀ u ∈ t, u ∈ G.K) →
      l.length ≤ t.length+1 → ∃ w, Perm w (t.map (fun u => cl (some u)) ++ l.map pt) ∧
        w.IsChain (Link G) ∧ ∀ u ∈ G.K, IsChain (Link G) (cl (some u)::w) by
    obtain ⟨w,p,h,_⟩ := aux G.I.toList G.K.toList (by simp) (by simp)
      (by simp; unfold num at m; omega)
    exact ⟨w,p,h⟩
  intro l
  induction l with
  | nil =>
    intro t _ _ _
    refine ⟨t.map (fun u => cl (some u)),by simp,?_⟩
    have chain : ∀ s : List ℕ, IsChain (Link G) (s.map (fun u => cl (some u))) := by
      intro s
      induction s with
      | nil => simp
      | cons x s ih =>
        apply ih.cons
        intro v hv
        cases s with
        | nil => simp at hv
        | cons y s => simp at hv; subst v; trivial
    exact ⟨chain t,fun u _ => chain (u::t)⟩
  | cons i l ih =>
    intro t il kt sz
    simp only [forall_mem_cons] at il
    cases t with
    | nil =>
      have eq : l=[] := by simpa using sz
      subst l
      exact ⟨[pt i],by simp,by simp,fun u hu => isChain_cons_cons.mpr ⟨a i il.1 u hu,by simp⟩⟩
    | cons v t =>
      simp only [forall_mem_cons] at kt
      obtain ⟨w,p,_,h⟩ := ih t il.2 kt.2 (by simpa using sz)
      have ch : IsChain (Link G) (pt i :: cl (some v) :: w) := isChain_cons_cons.mpr ⟨show Link G (pt i) (cl (some v)) from a i il.1 v kt.1,h v kt.1⟩
      refine ⟨pt i :: cl (some v) :: w,?_,ch,fun u hu =>
        isChain_cons_cons.mpr ⟨a i il.1 u hu,ch⟩⟩
      exact (Perm.cons _ (Perm.cons _ p)).trans ((Perm.swap _ _ _).trans
        (Perm.cons _ perm_middle.symm))

end Split199

