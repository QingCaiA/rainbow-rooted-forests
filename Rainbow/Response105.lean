import Rainbow.Glue105

open Finset Filter
namespace Rainbow.Stem
open Spectrum Profile Ranks Substitution
variable {P : Profile} {G : ℕ → ℕ → Prop} {r i j s : ℕ} {W : List (ℕ × ℕ)}

def Rate (P : Profile) (G : ℕ → ℕ → Prop) (d : ℕ) := Exact P.vertices (P.Edge G) d

theorem prediction (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r)
    (ok : Legal P.q r W) :
    let Q := batch P W
    Graph.Connected (Q.Edge G) Q.vertices ∧ Two Q.vertices (Q.Edge G) ∧
    Rate Q G (indexOfPower r (Outside P r ∨ Fires r W)) := by
  obtain ⟨eq,g,t⟩ := fold h ok
  have tree : Handle (batch P W).q G 2 := by rwa [eq]
  have f := classify hr tree g
  rwa [t] at f

theorem branches (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r)
    (ok : Legal P.q r W) :
    ((¬ Outside P r ∧ ¬ Fires r W) → Rate (batch P W) G (2*r+1)) ∧
      ((Outside P r ∨ Fires r W) → Rate (batch P W) G (2*r+2)) := by
  have u := (prediction hr d h ok).2.2
  unfold indexOfPower at u
  exact ⟨fun z => by rwa [if_neg (not_or.mpr z)] at u,
    fun z => by rwa [if_pos z] at u⟩

theorem single (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r)
    (hi : i < P.q) (le : s ≤ r) :
    Rate (plug P i s hi) G (indexOfPower r (Outside P r ∨ (2 ≤ i ∧ s=r))) := by
  obtain ⟨g,k⟩ := update h hi le
  have t := (classify (P:=plug P i s hi) hr d g).2.2
  rwa [k] at t

theorem oneRoot (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r)
    (cold : ¬ Outside P r) (hi : i < P.q) :
    Rate (plug P i r hi) G (if i < 2 then 2*r+1 else 2*r+2) := by
  have g := single hr d h hi le_rfl
  unfold indexOfPower at g
  split
  next p => rwa [if_neg (by simp [cold,not_le.mpr p])] at g
  next p => rwa [if_pos (.inr ⟨le_of_not_gt p,rfl⟩)] at g

noncomputable def probe (P : Profile) (i : ℕ) (L : List ℕ) :=
  batch P (L.map (fun x => (i,x)))

def Equivalent (P : Profile) (G : ℕ → ℕ → Prop) (r i j : ℕ) :=
  ∀ L : List ℕ, (∀ s ∈ L, s ≤ r) → ∃ α : ℝ,
    HasPower (probe P i L).vertices ((probe P i L).Edge G) α ∧
    HasPower (probe P j L).vertices ((probe P j L).Edge G) α

theorem probeLaw (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r) (hi : i < P.q)
    {L : List ℕ} (ok : ∀ s ∈ L, s ≤ r) :
    Rate (probe P i L) G (indexOfPower r (Outside P r ∨ (2 ≤ i ∧ r ∈ L))) := by
  have good : Legal P.q r (L.map (fun x => (i,x))) := by
    intro w hw
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp hw
    exact ⟨hi,ok _ m⟩
  have e : Fires r (L.map (fun x => (i,x))) ↔ 2 ≤ i ∧ r ∈ L := by
    constructor
    · rintro ⟨w,m,k,g⟩
      obtain ⟨s,a,rfl⟩ := List.mem_map.mp m
      change s=r at g
      exact ⟨k,g ▸ a⟩
    rintro ⟨l,m⟩
    exact ⟨(i,r),List.mem_map.mpr ⟨_,m,rfl⟩,l,rfl⟩
  have t := (prediction hr d h good).2.2
  rwa [e] at t

lemma gap (r : ℕ) : power (2*r+2) < power (2*r+1) := by
  unfold power
  apply add_lt_add_left
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast (by omega : 2*r+1 < 2*r+2))

/-- Complete contextual equivalence, with the input tree fixed.
The one-letter word [r] distinguishes the two different responses. -/
theorem equivalence (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r)
    (hi : i < P.q) (hj : j < P.q) :
    Equivalent P G r i j ↔ Outside P r ∨ (2 ≤ i ↔ 2 ≤ j) := by
  classical
  constructor
  · intro e
    by_cases active : Outside P r
    · exact .inl active
    right
    have ok : ∀ s ∈ [r], s ≤ r := by simp
    obtain ⟨α,a,b⟩ := e [r] ok
    have same := ((Exact.unique (probeLaw hr d h hi ok)).mp a).symm.trans
      ((Exact.unique (probeLaw hr d h hj ok)).mp b)
    simp only [indexOfPower,active,false_or,List.mem_singleton,and_true] at same
    by_cases x : 2 ≤ i <;> by_cases y : 2 ≤ j
    · exact iff_of_true x y
    · rw [if_pos x,if_neg y] at same
      exact ((gap r).ne same).elim
    · rw [if_neg x,if_pos y] at same
      exact ((gap r).ne same.symm).elim
    exact iff_of_false x y
  intro e L ok
  have eq : (Outside P r ∨ (2 ≤ i ∧ r ∈ L)) ↔ (Outside P r ∨ (2 ≤ j ∧ r ∈ L)) := by
    rcases e with g|g
    · simp [g]
    rw [g]
  have a := probeLaw hr d h hi ok
  rw [eq] at a
  exact ⟨_,a,probeLaw hr d h hj ok⟩

noncomputable def value (P : Profile) (G : ℕ → ℕ → Prop) (k : ℕ) := start P.vertices (P.Edge G) k

theorem splitRate (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r)
    (cold : ¬ Outside P r) (hi : i < P.q) (hj : j < P.q) (near : i < 2) (far : 2 ≤ j) :
    Rate P G (2*r+1) ∧ Rate (plug P i r hi) G (2*r+1) ∧
    Rate (plug P j r hj) G (2*r+2) ∧
    HasPower (plug P j r hj).vertices ((plug P j r hj).Edge G) (2-1/power (2*r+1)) ∧
    Tendsto (fun k => (value (plug P j r hj) G k:ℝ)/value (plug P i r hi) G k) atTop (nhds 0) := by
  have a := oneRoot hr d h cold hi
  have b := oneRoot hr d h cold hj
  rw [if_pos near] at a
  rw [if_neg (not_lt.mpr far)] at b
  have p := (classify hr d h).2.2
  rw [indexOfPower,if_neg cold] at p
  exact ⟨p,a,b,by rw [← reciprocalStep (by omega : 1 ≤ 2*r+1)];exact b,
    Exact.ratio a b (by omega) (by omega)⟩

theorem noFraction (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r)
    (ok : Legal P.q r W) :
    ¬ HasPower (batch P W).vertices ((batch P W).Edge G) ((13:ℝ)/11) := by
  intro e
  have a := (Exact.unique (prediction hr d h ok).2.2).mp e
  let n := indexOfPower r (Outside P r ∨ Fires r W)
  have pos : 0 < n := by unfold n indexOfPower;split <;> omega
  have b : ((13:ℝ)/11 - 1) * n = 1 := by
    rw [a,power,add_sub_cancel_left]
    exact div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  have k : 2*n=11 := by exact_mod_cast (show 2*(n:ℝ)=11 by linarith only [b])
  omega

end Rainbow.Stem
