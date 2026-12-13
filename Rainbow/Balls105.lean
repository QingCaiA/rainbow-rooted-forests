import Rainbow.Examples105

open Finset Filter
namespace Rainbow.Stem
open Spectrum Profile Ranks Substitution
variable {P : Profile} {G : ℕ → ℕ → Prop} {r i d a : ℕ} {u v : ℕ × ℕ}

noncomputable def strip (r : ℕ) := source 4 r (fun _ => r-1)

noncomputable def mirror (u : ℕ × ℕ) :=
  if u.2=0 then base (3-u.1) else (7-u.1,u.2)

lemma reflBase (i : ℕ) : mirror (base i) = base (3-i) := by simp [mirror,base]

lemma reflArm (ha : a < 8) (r x : ℕ) :
    mirror ((strip r).atArm a x) = (strip r).atArm (7-a) x := by
  by_cases e : x=0
  · simp only [atArm,if_pos e,reflBase,strip,source]
    exact congrArg base (by omega)
  simp only [atArm,if_neg e,mirror]

lemma twice (h : u ∈ (strip r).vertices) : mirror (mirror u) = u := by
  obtain ⟨a,z⟩ := u
  rcases member h with ⟨rfl,k⟩|⟨p,k,_⟩
  · change a < 4 at k
    simp [mirror,base,show 3-(3-a)=a by omega]
  change a < 8 at k
  simp [mirror,p,show 7-(7-a)=a by omega]

lemma cost (e : P.Edge G u v) : v.2 ≤ u.2+2 := by
  rcases e with ⟨_,_,_,_,_,rfl,rfl⟩|⟨a,_,x,y,⟨_,j,_,l,_,_,k⟩,rfl,rfl⟩
  · simp [base]
  rw [second,second]
  omega

lemma mirrorEdge (e : (strip r).Edge line u v)
    (hu : u.2 ≤ 2*(r-1)) (hv : v.2 ≤ 2*(r-1)) :
    (strip r).Edge line (mirror u) (mirror v) := by
  rcases e with ⟨i,hi,j,hj,g,rfl,rfl⟩|⟨a,ha,x,y,⟨ne,j,_,p,k,l,m⟩,rfl,rfl⟩
  · change i < 4 at hi
    change j < 4 at hj
    rw [reflBase,reflBase]
    exact edge_base (show 3-i < 4 by omega) (show 3-j < 4 by omega) (by unfold line at *;omega)
  change a < 8 at ha
  rw [reflArm ha,reflArm ha]
  rw [second] at hu hv
  have len : r-1 ≤ (strip r).len (7-a) := by simp only [strip,source];split <;> omega
  exact edge_arm (show 7-a < 8 by omega) ⟨ne,j,by omega,p,k,l,m⟩

/-- The ball consists of points reachable by at most d edges of the full graph. -/
noncomputable def within {W : Type*} (E : W → W → Prop) (o : W) (d : ℕ) : W → Prop :=
  Nat.rec (motive := fun _ => W → Prop) (fun u => u=o)
    (fun _ T u => T u ∨ ∃ v, T v ∧ E v u) d

lemma edgeEnd (e : P.Edge G u v) : v ∈ P.vertices := by
  rcases e with ⟨i,_,j,hj,_,_,rfl⟩|⟨a,ha,x,y,⟨_,j,h,_,_,_,l⟩,_,rfl⟩
  · exact base_in hj
  exact arm_in ha (by omega)

lemma reflectWalk (hi : i < 4) (dr : d < r)
    (p : within ((strip r).Edge line) (base i) d u) :
    u ∈ (strip r).vertices ∧ u.2 ≤ 2*d ∧
    within ((strip r).Edge line) (base (3-i)) d (mirror u) := by
  induction d generalizing u with
  | zero =>
    change u = base i at p
    subst u
    exact ⟨base_in hi,le_rfl,reflBase _⟩
  | succ d ih =>
    change within ((strip r).Edge line) (base i) d u ∨ ∃ v, within ((strip r).Edge line) (base i) d v ∧ (strip r).Edge line v u at p
    rcases p with p|⟨v,p,e⟩
    · obtain ⟨h,k,g⟩ := ih (by omega) p
      exact ⟨h,by omega,Or.inl g⟩
    obtain ⟨_,k,g⟩ := ih (by omega) p
    have := cost e
    exact ⟨edgeEnd e,by omega,Or.inr ⟨_,g,mirrorEdge e (by omega) (by omega)⟩⟩

/-- A single map, in both directions, preserves the centres, all
vertices in the balls and the adjacency relation on the induced graphs. -/
def LocalIso {W : Type*} (E : W → W → Prop) (a b : W) (d : ℕ) (f : W → W) :=
  f a=b ∧ f b=a ∧
  (∀ u, within E a d u → within E b d (f u) ∧ f (f u)=u) ∧
  (∀ u, within E b d u → within E a d (f u) ∧ f (f u)=u) ∧
  ∀ u v, within E a d u → within E a d v → (E u v ↔ E (f u) (f v))

theorem localIso (dr : d < r) :
    LocalIso ((strip r).Edge line) (base 1) (base 2) d mirror := by
  have left := fun u => reflectWalk (u:=u) (by decide : 1 < 4) dr
  have right := fun u => reflectWalk (u:=u) (by decide : 2 < 4) dr
  refine ⟨rfl,rfl,fun u h => ⟨(left u h).2.2,twice (left u h).1⟩,
    fun u h => ⟨(right u h).2.2,twice (right u h).1⟩,?_⟩
  intro u v hu hv
  obtain ⟨ux,a,b⟩ := left u hu
  obtain ⟨vx,g,k⟩ := left v hv
  constructor
  · exact fun e => mirrorEdge e (by omega) (by omega)
  intro e
  have := (right _ b).2.1
  have := (right _ k).2.1
  simpa only [twice ux,twice vx] using mirrorEdge e (by omega) (by omega)

end Rainbow.Stem
