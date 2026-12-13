import Rainbow.Grow105
import Rainbow.Exponent100

open Finset Filter
namespace Rainbow.Stem
open Spectrum Profile Ranks Substitution
variable {P : Profile} {G : ℕ → ℕ → Prop} {i r q : ℕ}

lemma weaken (t : P.Twin r i) {s : ℕ} (l : s ≤ r) : P.Twin s i := by
  obtain ⟨a,u,b,v,e,h,g,m,n⟩ := t
  exact ⟨a,u,b,v,e,h,g,l.trans m,l.trans n⟩

/-- A second deep site away from the anchor suffices. The supporting
chain need not contain all branches of the tree. -/
theorem separated (hr : 2 ≤ r) (b : Tree P.q G) (full : P.Full 1)
    (cap : P.Bounded r) (top : P.Twin r 0) (hi : i < P.q)
    (pos : 0 < i) (away : ¬ G i 0) (other : P.Twin r i) :
    Exact P.vertices (P.Edge G) (2*r+2) := by
  obtain ⟨D,sub,z,y,p,k⟩ := b.ancestors hi
  apply evenExact (by omega : 1 ≤ r) b.sym b.loop b.forest cap
  apply blockade (by omega) sub
  · intro u hu
    refine ⟨full _ (mem_range.mp (sub hu)),?_⟩
    by_cases e : u=0
    · exact .inl (e.symm ▸ top)
    by_cases g : u=i
    · subst u;exact .inl other
    obtain ⟨v,hv,w,hw,l,m,s,t⟩ := k u hu e g
    exact .inr ⟨v,hv,w,hw,by omega,s,t⟩
  intro few
  obtain ⟨j,hj,lt,e⟩ := p pos
  have nz : j ≠ 0 := fun a => away (a ▸ e)
  obtain ⟨v,hv,w,hw,l,m,s,t⟩ := k j hj nz lt.ne
  have := few _ hv _ hj (b.sym _ _ s) _ hj _ hw t
  omega

/-- A pair of maximum arms somewhere beyond the first two sites. -/
def Outside (P : Profile) (r : ℕ) :=
  ∃ i, 2 ≤ i ∧ i < P.q ∧ P.Twin r i

/-- Either such a pair exists or every arm beyond the first two sites is short. -/
def Eligible (P : Profile) (r : ℕ) :=
  P.Full 1 ∧ P.Bounded r ∧ P.Twin r 0 ∧
    (¬ Outside P r → ∀ a < P.m, 2 ≤ P.parent a → P.len a < r)

noncomputable def indexOfPower (r : ℕ) (far : Prop) : ℕ := by
  classical
  exact if far then 2*r+2 else 2*r+1

theorem classify (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r) :
    Graph.Connected (P.Edge G) P.vertices ∧ Two P.vertices (P.Edge G) ∧
    Exact P.vertices (P.Edge G) (indexOfPower r (Outside P r)) := by
  classical
  obtain ⟨full,cap,top,clean⟩ := h
  have ne := d.room
  refine ⟨d.toTree.connected (by omega),d.toTree.two (full _ (by omega)),?_⟩
  unfold indexOfPower
  split
  next e =>
    obtain ⟨i,lo,hi,other⟩ := e
    exact separated hr d.toTree full cap top hi (by omega) (d.far hi lo) other
  next e =>
    apply odd hr d ⟨_,top⟩
    intro a ha
    unfold height
    simp only [mem_range]
    split
    · exact cap _ ha
    exact Nat.le_sub_one_of_lt (clean e a ha (by omega))

/-- The tests below are genuinely outside the closed-component hypothesis
whenever a short leaf remains. -/
lemma Tree.propagate {D : Finset ℕ} (b : Tree q G) (cut : Closed (range q) D G)
    (hi : i < q) : i ∈ D ↔ 0 ∈ D := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases z : i=0
    · rw [z]
    obtain ⟨j,l,g⟩ := b.prev i (by omega) hi
    exact (cut _ (mem_range.mpr hi) _ (mem_range.mpr (l.trans hi)) g).trans (ih j l (l.trans hi))

theorem noFrame (b : Tree P.q G) (hi : i < P.q) (short : ¬ P.Twin r i)
    (leaf : ∀ a < P.q, ∀ c < P.q, G i a → G i c → a=c) :
    ¬ ∃ D, Frame P G (range P.q) D r := by
  rintro ⟨D,f⟩
  obtain ⟨j,m,_⟩ := f.anchor
  have u := (b.propagate f.cut hi).mpr ((b.propagate f.cut (mem_range.mp (f.sub m))).mp m)
  obtain ⟨a,ha,c,hc,ne,e,g⟩ := (f.held _ u).2.resolve_left short
  exact ne (leaf _ (mem_range.mp (f.sub ha)) _ (mem_range.mp (f.sub hc)) e g)

end Rainbow.Stem
