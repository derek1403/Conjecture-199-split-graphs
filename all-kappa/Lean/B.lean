import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Lattice.Basic

namespace Split199
open List
set_option maxHeartbeats 1000000
/-- The two copies of Nat are disjoint labels. A cross edge is tested only
on the given finite supports. -/
structure SplitGraph where
  K : Finset ℕ
  I : Finset ℕ
  edge : ℕ → ℕ → Bool -- point, clique

abbrev CVertex := Option ℕ
abbrev Vertex := Sum CVertex ℕ
def cl (u : CVertex) : Vertex := .inl u
def pt (y : ℕ) : Vertex := .inr y
def z := cl none

def SplitGraph.N (G : SplitGraph) (y : ℕ) := G.K.filter (fun u => G.edge y u)
def SplitGraph.R (G : SplitGraph) (u : ℕ) := G.I.filter (fun y => G.edge y u)

def ClassS (G : SplitGraph) (c : ℤ) : Prop :=
  1 ≤ c ∧ G.K.Nonempty ∧
  (∀ y ∈ G.I, c ≤ ((G.N y).card : ℤ)) ∧
  (∀ u ∈ G.K, ((G.R u).card : ℤ) ≤ c+1) ∧
  ∀ u ∈ G.K, ∀ v ∈ G.K,
    (((G.R u \ G.R v) ∪ (G.R v \ G.R u)).card : ℤ) ≤ c

def Sees (G : SplitGraph) (y : ℕ) : CVertex → Prop
  | none => True
  | some u => G.edge y u = true

/-- Only queried on distinct consecutive entries, by the permutation condition. -/
def Link (G : SplitGraph) : Vertex → Vertex → Prop
  | .inl _, .inl _ => True
  | .inl u, .inr y | .inr y, .inl u => Sees G y u
  | .inr _, .inr _ => False

noncomputable def ground (G : SplitGraph) : List Vertex :=
  G.K.toList.map (fun u => cl (some u)) ++ G.I.toList.map pt

def Traceable (G : SplitGraph) : Prop :=
  ∃ l, Perm l (ground G) ∧ IsChain (Link G) l

structure Block where
  a : CVertex
  b : CVertex
  vs : List Vertex

def tip (u : CVertex) : Block := ⟨u,u,[cl u]⟩
def cat (L : Block) (y : ℕ) (R : Block) : Block :=
  ⟨L.a,R.b,L.vs ++ pt y :: R.vs⟩
def flipB (B : Block) : Block := ⟨B.b,B.a,B.vs.reverse⟩

inductive Alt (G : SplitGraph) : Block → Prop
  | one (u) : Alt G (tip u)
  | join {L R y} : Alt G L → Alt G R → Sees G y L.b → Sees G y R.a → Alt G (cat L y R)

variable {G : SplitGraph} {x y : ℕ} {L R D : Block} {F H : List Block}

theorem Alt.flip (b : Alt G L) : Alt G (flipB L) := by
  induction b with
  | one u => exact .one u
  | @join L R y l r a b il ir =>
    have : flipB (cat L y R) = cat (flipB R) y (flipB L) := by
      simp [flipB,cat]
    rw [this]
    exact .join ir il b a

theorem Alt.ends (b : Alt G L) :
    L.vs.head? = some (cl L.a) ∧ L.vs.getLast? = some (cl L.b) := by
  induction b with
  | one u => simp [tip]
  | @join L R y l r a b il ir =>
    have nr : R.vs ≠ [] := by
      intro e
      have := ir.2
      simp [e] at this
    simp [cat,List.head?_append,List.getLast?_append,il.1]
    simp [List.getLast?_cons,ir.2]

theorem Alt.chain (b : Alt G L) : IsChain (Link G) L.vs := by
  induction b with
  | one u => simp [tip]
  | @join L R y l r a b il ir =>
    have h : IsChain (Link G) ([pt y] ++ R.vs) := by
      apply IsChain.append (by simp) ir
      simpa [r.ends.1,Link,cl,pt] using b
    apply il.append h
    simpa [l.ends.2,Link,cl,pt] using a

def flat (F : List Block) := F.flatMap Block.vs
def Legal (G : SplitGraph) (x : ℕ) (F : List Block) : Prop :=
  (∀ B ∈ F, Alt G B) ∧ Perm (pt x :: flat F) (z :: ground G)

inductive Step (G : SplitGraph) : List Block → List Block → Prop
  | reorder {F H : List Block} (e : Perm F H) : Step G F H
  | reverse {L : Block} {F : List Block} : Step G (L :: F) (flipB L :: F)
  | other {L R : Block} {y : ℕ} {D : Block} {F : List Block} (l : Alt G L) (r : Alt G R) (edge : Sees G y D.b) :
      Step G (cat L y R :: D :: F) (L :: cat D y R :: F)
  | same {L R : Block} {y : ℕ} {F : List Block} (l : Alt G L) (r : Alt G R) (edge : Sees G y L.a) (proper : L.a ≠ L.b) :
      Step G (cat L y R :: F) (cat (flipB L) y R :: F)

theorem Alt.cut (l : Alt G (cat L y R)) (hL : Alt G L) (hR : Alt G R) :
    Sees G y L.b ∧ Sees G y R.a := by
  have ch := l.chain
  change IsChain (Link G) (L.vs ++ pt y :: R.vs) at ch
  rw [show L.vs ++ pt y :: R.vs = L.vs ++ [pt y] ++ R.vs by simp] at ch
  have k := (isChain_append.mp ch).2.2
  have j := (isChain_append.mp (isChain_append.mp ch).1).2.2
  constructor
  · simpa [hL.ends.2,Link,cl,pt] using j
  · simpa [getLast?_append,hR.ends.1,Link,cl,pt] using k

theorem Step.preserves (s : Step G F H) (old : Legal G x F) : Legal G x H := by
  rcases old with ⟨good,cover⟩
  cases s with
  | reorder e =>
    refine ⟨fun B b => good B (e.mem_iff.mpr b), ?_⟩
    exact (Perm.cons _ (e.symm.flatMap (fun a _ => Perm.refl a.vs))).trans cover
  | reverse =>
    simp only [Legal,forall_mem_cons] at good ⊢
    refine ⟨⟨good.1.flip,good.2⟩, ?_⟩
    apply Perm.trans _ cover
    simp only [flat,flatMap_cons,flipB,perm_cons]
    exact Perm.append_right _ (reverse_perm _)
  | @other L R y D F l r edge =>
    simp only [Legal,forall_mem_cons] at good ⊢
    refine ⟨⟨l,.join good.2.1 r edge (good.1.cut l r).2,good.2.2⟩,?_⟩
    apply Perm.trans _ cover
    simp only [flat,flatMap_cons,cat,append_assoc,cons_append,perm_cons]
    exact Perm.append_left _ (perm_append_comm_assoc D.vs (pt y :: R.vs) _)
  | @same L R y F l r edge proper =>
    simp only [Legal,forall_mem_cons] at good ⊢
    refine ⟨⟨.join l.flip r edge (good.1.cut l r).2,good.2⟩,?_⟩
    apply Perm.trans _ cover
    simp only [flat,flatMap_cons,cat,flipB,append_assoc,cons_append,perm_cons]
    exact Perm.append_right _ (reverse_perm _)

inductive Orbit (G : SplitGraph) (F : List Block) : List Block → Prop
  | base : Orbit G F F
  | move {U V} : Orbit G F U → Step G U V → Orbit G F V

theorem Orbit.preserves (s : Orbit G F H) (old : Legal G x F) : Legal G x H := by
  induction s with
  | base => exact old
  | move _ step ih => exact step.preserves ih

private theorem stitch (l : Alt G L) (r : Alt G R) (good : ∀ B ∈ F, Alt G B) :
    IsChain (Link G) (L.vs ++ (flat F ++ R.vs)) ∧
    (L.vs ++ (flat F ++ R.vs)).head? = some (cl L.a) ∧
    (L.vs ++ (flat F ++ R.vs)).getLast? = some (cl R.b) := by
  induction F generalizing L with
  | nil =>
    simp only [flat,flatMap_nil,nil_append]
    refine ⟨l.chain.append r.chain ?_,?_,?_⟩
    · simp [l.ends.2,r.ends.1,Link,cl]
    · simp [head?_append,l.ends.1]
    · simp [getLast?_append,r.ends.2]
  | cons D F ih =>
    simp only [forall_mem_cons] at good
    have sub := ih good.1 good.2
    rw [show flat (D::F) ++ R.vs = D.vs ++ (flat F ++ R.vs) by simp [flat]]
    refine ⟨l.chain.append sub.1 ?_,?_,?_⟩
    · simp [l.ends.2,sub.2.1,Link,cl]
    · simp [head?_append,l.ends.1]
    · simp [getLast?_append,sub.2.2]

theorem two_blocks (old : Legal G x (L :: R :: F))
    (a : Sees G x L.a) (b : Sees G x R.b) : Traceable G := by
  rcases old with ⟨good,cover⟩
  simp only [forall_mem_cons] at good
  have seq := stitch good.1 good.2.1 good.2.2
  let w := L.vs ++ (flat F ++ R.vs)
  have perm : Perm (pt x :: w) (z :: ground G) := by
    apply Perm.trans _ cover
    exact Perm.cons _ (Perm.append_left _ perm_append_comm)
  have start : IsChain (Link G) ([pt x] ++ w) := by
    apply IsChain.append (by simp) seq.1
    simpa [w,seq.2.1,cl,pt,Link] using a
  have finish : IsChain (Link G) (w ++ [pt x]) := by
    apply seq.1.append (by simp)
    simpa [w,seq.2.2,cl,pt,Link] using b
  have inw : z ∈ w := by
    have hz := perm.mem_iff.mpr (show z ∈ z :: ground G by simp)
    simpa [z,cl,pt] using hz
  obtain ⟨u,v,split⟩ := List.mem_iff_append.mp inw
  rw [split] at perm start finish
  rw [← append_assoc] at start
  rw [append_assoc,cons_append] at finish
  have h1 := (isChain_append.mp start).1
  have h2 := (isChain_append.mp finish).2.1.tail
  refine ⟨v ++ pt x :: u,?_,?_⟩
  · apply (perm_cons z).mp
    apply Perm.trans _ perm
    have h : Perm (v ++ pt x :: u) (pt x :: (u ++ v)) :=
      perm_middle.trans (Perm.cons _ perm_append_comm)
    exact (Perm.cons z h).trans ((Perm.swap _ _ _).trans (Perm.cons _ perm_middle.symm))
  · apply IsChain.append (isChain_append.mp h2).1 h1
    simpa using (isChain_append.mp h2).2.2

variable {P T : List Block} {u : CVertex}

theorem Step.attach (s : Step G F H) (P : List Block) : Step G (F ++ P) (H ++ P) := by
  cases s with
  | reorder e => exact .reorder (e.append_right P)
  | reverse => exact .reverse
  | other l r e => exact .other l r e
  | same l r e n => exact .same l r e n

theorem Orbit.attach (s : Orbit G F H) (P : List Block) : Orbit G (F ++ P) (H ++ P) := by
  induction s with
  | base => exact .base
  | move _ step ih => exact .move ih (step.attach P)

def Outside (G : SplitGraph) (F : List Block) (v : CVertex) : Prop :=
  ∃ D T, Orbit G F (D :: T) ∧ D.b = v

def Protected (G : SplitGraph) (x : ℕ) (P : List Block) : Prop :=
  (P = [] ∧ ∀ D T, Legal G x (D :: T) → ¬ Sees G x D.b) ∨
  (∃ D, P = [D] ∧ Sees G x D.b ∧
    ∀ E T, Legal G x (E :: T) → Sees G x E.b → D.vs.length ≤ E.vs.length)

theorem outside_disjoint (nt : ¬ Traceable G) (old : Legal G x (F ++ P))
    (protect : Protected G x P) (out : Outside G F u) : ¬ Sees G x u := by
  obtain ⟨D,T,o,rfl⟩ := out
  have le := (o.attach P).preserves old
  rcases protect with ⟨rfl,none⟩ | ⟨B,rfl,b,_⟩
  · exact none D T (by simpa using le)
  · have p : Perm ((D::T) ++ [B]) (D::B::T) := Perm.cons _ (by simp)
    have v := (Step.reorder p).preserves le
    have w := (Step.reverse (G:=G) (L:=D) (F:=B::T)).preserves v
    exact fun d => nt (two_blocks w d b)

def EndOf (D : Block) (v : CVertex) := D.a = v ∨ D.b = v

theorem cap_property (o : Orbit G F (cat L y R :: T))
    (l : Alt G L) (r : Alt G R) (fixed : ¬ Outside G F L.b)
    (endpt : ∃ D ∈ cat L y R :: T, EndOf D u) (see : Sees G y u) :
    u = R.b := by
  obtain ⟨D,d,ed⟩ := endpt
  rcases List.mem_cons.mp d with rfl|dt
  · rcases ed with h|h
    · change L.a = u at h
      subst u
      by_cases eq : L.a = L.b
      · exact (fixed ⟨_,_,o.move .reverse,eq⟩).elim
      · exact (fixed ⟨_,_,(o.move (.same l r see eq)).move .reverse,rfl⟩).elim
    · exact h.symm
  · obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp dt
    have or1 := o.move (.reorder (Perm.cons _ perm_middle))
    rcases ed with h|h
    · subst u
      have or2 := ((or1.move (.reorder (Perm.swap _ _ _))).move .reverse).move
        (.reorder (Perm.swap _ _ _))
      exact (fixed ⟨_,_,or2.move (.other l r see),rfl⟩).elim
    · subst u
      exact (fixed ⟨_,_,or1.move (.other l r see),rfl⟩).elim

end Split199
