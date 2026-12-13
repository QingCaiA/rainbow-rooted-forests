import Rainbow.Criterion105

open Finset Filter
namespace Rainbow.Stem
open Spectrum Profile Ranks Substitution
variable {P : Profile} {G : ℕ → ℕ → Prop} {i j s r a : ℕ}

/-- Add two independent arms using previously unused arm indices. -/
noncomputable def plug (P : Profile) (i s : ℕ) (hi : i < P.q) : Profile :=
  ⟨P.q,P.m+2,fun a => if a < P.m then P.parent a else i,
    fun a => if a < P.m then P.len a else s,
    by intro a _;simp only;split;exact P.valid _ (by assumption);exact hi⟩

noncomputable def node (i a z : ℕ) := if z=0 then base i else (a,z)

lemma old (hi : i < P.q) (ha : a < P.m) (s z) :
    (plug P i s hi).atArm a z = P.atArm a z := by simp [atArm,plug,ha]

lemma added (hi : i < P.q) (ha : P.m ≤ a) (s z) :
    (plug P i s hi).atArm a z = node i a z := by simp [atArm,plug,node,not_lt.mpr ha]

theorem attachment (hi : i < P.q) (s) (u v : ℕ × ℕ) :
    ((plug P i s hi).Edge G u v ↔ P.Edge G u v ∨
      ∃ a, P.m ≤ a ∧ a < P.m+2 ∧ ∃ x y, ChainRate.loose s x y ∧
        u = node i a x ∧ v = node i a y) := by
  constructor
  · rintro (e|⟨a,ha,x,y,e,h,g⟩)
    · exact .inl (.inl e)
    by_cases k : a < P.m
    · rw [old hi k] at h g
      exact .inl (.inr ⟨a,k,x,y,by simpa only [plug,if_pos k] using e,h,g⟩)
    rw [added hi (le_of_not_gt k)] at h g
    exact .inr ⟨a,le_of_not_gt k,ha,x,y,by simpa only [plug,if_neg k] using e,h,g⟩
  rintro ((e|⟨a,ha,x,y,e,h,g⟩)|⟨a,k,ha,x,y,e,h,g⟩)
  · exact .inl e
  · refine .inr ⟨a,show a < P.m+2 by omega,x,y,?_,by rwa [old hi ha],by rwa [old hi ha]⟩
    simpa only [plug,if_pos ha] using e
  refine .inr ⟨a,ha,x,y,?_,by rwa [added hi k],by rwa [added hi k]⟩
  simpa only [plug,if_neg (not_lt.mpr k)] using e

theorem sites (hi : i < P.q) (s a z) :
    (a,z) ∈ (plug P i s hi).vertices ↔ (a,z) ∈ P.vertices ∨
      (P.m ≤ a ∧ a < P.m+2 ∧ 0 < z ∧ z ≤ 2*s) := by
  constructor
  · intro m
    rcases member m with ⟨rfl,h⟩|⟨nz,h,sz⟩
    · exact .inl (base_in h)
    by_cases k : a < P.m
    · simp only [plug,if_pos k] at sz
      exact .inl (by simpa only [atArm,if_neg nz] using arm_in k sz)
    simp only [plug,if_neg k] at sz
    exact .inr ⟨le_of_not_gt k,h,by omega,sz⟩
  rintro (m|⟨k,h,p,l⟩)
  · rcases member m with ⟨rfl,h⟩|⟨nz,h,sz⟩
    · exact base_in (P:=plug P i s hi) h
    have t : z ≤ 2*(plug P i s hi).len a := by simpa only [plug,if_pos h] using sz
    simpa only [atArm,if_neg nz] using arm_in (P:=plug P i s hi) (a:=a)
      (show a < P.m+2 by omega) t
  have t : z ≤ 2*(plug P i s hi).len a := by simpa only [plug,if_neg (not_lt.mpr k)] using l
  simpa only [atArm,if_neg p.ne'] using arm_in (P:=plug P i s hi) (a:=a) h t

lemma keep (hi : i < P.q) (s) (t : P.Twin r j) : (plug P i s hi).Twin r j := by
  obtain ⟨a,h,b,k,e,g,d,u,v⟩ := t
  refine ⟨a,show a < P.m+2 by omega,b,show b < P.m+2 by omega,e,?_⟩
  simpa only [plug,if_pos h,if_pos k] using And.intro g (And.intro d (And.intro u v))

lemma install (hi : i < P.q) (s) : (plug P i s hi).Twin s i := by
  refine ⟨P.m,show P.m < P.m+2 by omega,P.m+1,show P.m+1 < P.m+2 by omega,by omega,?_⟩
  simp [plug]

theorem update (h : Eligible P r) (hi : i < P.q) (le : s ≤ r) :
    Eligible (plug P i s hi) r ∧
    (Outside (plug P i s hi) r ↔ Outside P r ∨ (2 ≤ i ∧ s=r)) := by
  obtain ⟨full,cap,top,low⟩ := h
  have lift : Outside P r → Outside (plug P i s hi) r := by
    rintro ⟨j,l,u,t⟩
    exact ⟨j,l,u,keep hi s t⟩
  have add : 2 ≤ i ∧ s=r → Outside (plug P i s hi) r := by
    rintro ⟨l,rfl⟩
    exact ⟨i,l,hi,install hi _⟩
  have clean (z : ¬ Outside P r) (k : ¬ (2 ≤ i ∧ s=r)) (a)
      (m : 2 ≤ (plug P i s hi).parent a) : (plug P i s hi).len a < r := by
    by_cases b : a < P.m
    · simp only [plug,if_pos b] at m ⊢
      exact low z a b m
    simp only [plug,if_neg b] at m ⊢
    omega
  refine ⟨⟨fun j hj => keep hi _ (full _ hj),?_,keep hi _ top,
    fun n a _ => clean (fun e => n (lift e)) (fun e => n (add e)) a⟩,?_,Or.rec lift add⟩
  · intro a _
    simp only [plug]
    split
    · exact cap _ (by assumption)
    exact le
  rintro ⟨j,l,_,a,_,_,_,_,p,_,v,_⟩
  by_contra no
  exact (not_lt_of_ge v) (clean (fun e => no (.inl e)) (fun e => no (.inr e)) a (p.symm ▸ l))

noncomputable def applyPair (P : Profile) (w : ℕ × ℕ) : Profile :=
  if h : w.1 < P.q then plug P w.1 w.2 h else P

noncomputable def batch (P : Profile) (W : List (ℕ × ℕ)) := W.foldl applyPair P

def Legal (q r : ℕ) (W : List (ℕ × ℕ)) :=
  ∀ w ∈ W, w.1 < q ∧ w.2 ≤ r

def Fires (r : ℕ) (W : List (ℕ × ℕ)) :=
  ∃ w ∈ W, 2 ≤ w.1 ∧ w.2 = r

theorem merge (P : Profile) (r : ℕ) (A B : List (ℕ × ℕ)) :
    batch P (A ++ B) = batch (batch P A) B ∧
    (Fires r (A ++ B) ↔ Fires r A ∨ Fires r B) := by
  refine ⟨List.foldl_append,?_⟩
  simp only [Fires,List.mem_append]
  constructor
  · rintro ⟨w,m|m,h⟩
    · exact .inl ⟨w,m,h⟩
    exact .inr ⟨w,m,h⟩
  rintro (⟨w,m,h⟩|⟨w,m,h⟩)
  · exact ⟨w,.inl m,h⟩
  exact ⟨w,.inr m,h⟩

theorem fold {W : List (ℕ × ℕ)} (h : Eligible P r) (ok : Legal P.q r W) :
    (batch P W).q = P.q ∧ Eligible (batch P W) r ∧
    (Outside (batch P W) r ↔ Outside P r ∨ Fires r W) := by
  induction W generalizing P with
  | nil => simp [batch,h,Fires]
  | cons w W ih =>
    obtain ⟨hi,le⟩ := ok w (.head _)
    obtain ⟨g,step⟩ := update h hi le
    have next : Legal (plug P w.1 w.2 hi).q r W := fun x m => ok x (.tail _ m)
    obtain ⟨u,a,e⟩ := ih g next
    have eq : batch P (w::W) = batch (plug P w.1 w.2 hi) W := by
      simp only [batch,List.foldl_cons,applyPair,dif_pos hi]
    rw [eq]
    refine ⟨u,a,?_⟩
    rw [e,step,or_assoc]
    have : Fires r (w::W) ↔ (2 ≤ w.1 ∧ w.2=r) ∨ Fires r W := by
      simpa only [Fires,List.mem_singleton,exists_eq_left,List.singleton_append] using
        (merge P r [w] W).2
    rw [this]

end Rainbow.Stem
