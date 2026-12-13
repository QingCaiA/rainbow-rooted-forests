import Rainbow.Response105

open Finset Filter
namespace Rainbow.Stem
open Spectrum Profile Ranks Substitution
variable {q r i : ℕ} {G : ℕ → ℕ → Prop} {f : ℕ → ℕ}

lemma lineHandle (hq : 2 < q) : Handle q line 2 := by
  refine ⟨⟨line_sym,line_loop,?_,?_⟩,Or.inr rfl,hq,?_,?_⟩
  · intro i h _
    exact ⟨i-1,by omega,.inr (by omega)⟩
  all_goals unfold line;intros;omega

noncomputable def source (q r : ℕ) (f : ℕ → ℕ) : Profile :=
  ⟨q,2*q,fun a => a/2,fun a => if a<2 then r else f a,by intro a h;change a/2 < q;omega⟩

def Short (q r : ℕ) (f : ℕ → ℕ) := ∀ a < 2*q, 2 ≤ a → 1 ≤ f a ∧ f a < r

lemma fresh (hr : 2 ≤ r) (hq : 2 < q) (hf : Short q r f) :
    Eligible (source q r f) r ∧ ¬ Outside (source q r f) r := by
  have len (a) (ha : a < 2*q) : 1 ≤ (source q r f).len a ∧ (source q r f).len a ≤ r := by
    simp only [source]
    split
    · omega
    have := hf a ha (by omega)
    omega
  have small (a) (ha : a < (source q r f).m) (p : 1 ≤ (source q r f).parent a) :
      (source q r f).len a < r := by
    change 1 ≤ a/2 at p
    simpa only [source,if_neg (show ¬ a < 2 by omega)] using (hf a ha (by omega)).2
  refine ⟨⟨?_,fun a ha => (len a ha).2,?_,fun _ a ha p => small _ ha (by omega)⟩,?_⟩
  · intro i hi
    change i < q at hi
    exact ⟨2*i,show 2*i < 2*q by omega,2*i+1,show 2*i+1 < 2*q by omega,by omega,
      show 2*i/2=i by omega,show (2*i+1)/2=i by omega,
      (len _ (by omega : 2*i < 2*q)).1,(len _ (by omega : 2*i+1 < 2*q)).1⟩
  · exact ⟨0,show 0 < 2*q by omega,1,show 1 < 2*q by omega,by decide,rfl,rfl,le_rfl,le_rfl⟩
  rintro ⟨j,l,_,a,k,_,_,_,e,_,v,_⟩
  exact (not_lt_of_ge v) (small _ k (by omega))

theorem allSites (hr : 2 ≤ r) (d : Handle q G 2) (hf : Short q r f) :
    Rate (source q r f) G (2*r+1) ∧
    ∀ u, ∀ hu : u < q, Rate (plug (source q r f) u r hu) G
      (if u < 2 then 2*r+1 else 2*r+2) := by
  obtain ⟨e,k⟩ := fresh hr d.room hf
  have h := (classify (P:=source q r f) hr d e).2.2
  rw [indexOfPower,if_neg k] at h
  exact ⟨h,fun _ hu => oneRoot (P:=source q r f) hr d e k hu⟩

/-- The values are the pre-registered input table, indexed from zero. -/
noncomputable def table (a : ℕ) : ℕ :=
  if a=2 ∨ a=4 ∨ a=8 ∨ a=9 ∨ a=11 then 2 else 1

theorem testPath :
    Rate (source 7 3 table) line 7 ∧
    ∀ u, ∀ hu : u < 7, Rate (plug (source 7 3 table) u 3 hu) line
      (if u < 2 then 7 else 8) := by
  apply allSites (q:=7) (r:=3) (by decide) (lineHandle (by decide))
  intro a _ _
  unfold table
  split <;> omega

noncomputable def dad (i : ℕ) := if i=3 ∨ i=4 ∨ i=6 then 2 else i-1

def fork (i j : ℕ) := (j < i ∧ dad i=j) ∨ (i < j ∧ dad j=i)

lemma forkHandle : Handle 9 fork 2 := by
  have prior (i) (hi : 0 < i) : dad i < i := by unfold dad;split <;> omega
  refine ⟨⟨fun _ _ h => h.symm,?_,fun i hi _ => ⟨_,prior i hi,.inl ⟨prior i hi,rfl⟩⟩,?_⟩,
    Or.inr rfl,by decide,?_,?_⟩
  · intro i
    simp [fork]
  · unfold fork;intros;omega
  · intro i hi j hj e
    simp only [fork,dad] at e
    split_ifs at e <;> omega
  intro i hi h j hj e
  simp only [fork,dad] at e
  split_ifs at e <;> omega

noncomputable def mixedArms (a : ℕ) := if a%2=0 then 1+(a/2)%3 else 1

theorem testFork :
    Rate (source 9 4 mixedArms) fork 9 ∧
    ∀ u, ∀ hu : u < 9, Rate (plug (source 9 4 mixedArms) u 4 hu) fork
      (if u < 2 then 9 else 10) := by
  apply allSites (q:=9) (r:=4) (by decide) forkHandle
  intro a _ _
  unfold mixedArms
  split <;> omega

end Rainbow.Stem
