import Rainbow.Invisible105

open Finset Filter
namespace Rainbow.Stem
open Spectrum Profile Ranks Substitution
variable {P : Profile} {G : ℕ → ℕ → Prop} {r s i m b t : ℕ}

/-- Glue two copies of the same chain, each rooted at its first joint. -/
noncomputable def double (P : Profile) (i s : ℕ) (hi : i < P.q) :=
  plug (plug P i 1 hi) i s hi

noncomputable def pathAt (m i b z : ℕ) :=
  if z ≤ 2 then node i (m+b) (2-z) else node i (m+2+b) (z-2)

lemma farther (m i b z) (h : 2 ≤ z) :
    pathAt m i b z = node i (m+2+b) (z-2) := by
  rcases h.eq_or_lt with rfl|l
  · simp [pathAt,node]
  exact if_neg (by omega)

lemma coords (m i b z) :
    pathAt m i b z =
      if z < 2 then (m+b,2-z) else if z=2 then base i else (m+2+b,z-2) := by
  unfold pathAt node
  split_ifs <;> first | rfl | omega

theorem overlap (m i z w) (hb : b < 2) (ht : t < 2) :
    pathAt m i b z = pathAt m i t w ↔ z=w ∧ (b=t ∨ z=2) := by
  rw [coords,coords]
  unfold base
  split_ifs <;> simp only [Prod.mk.injEq] <;> constructor <;> intro h <;> try omega
  all_goals simp_all

theorem privateSites (hi : i < P.q) (hb : b < 2) (s z : ℕ) (h : z ≤ 2*(s+1)) :
    pathAt P.m i b z ∈ (double P i s hi).vertices ∧
    (pathAt P.m i b z ∈ P.vertices ↔ z=2) ∧ (z=2 → pathAt P.m i b z=base i) := by
  rw [coords]
  unfold double
  split
  next a =>
    rw [sites,sites]
    have out : (P.m+b,2-z) ∉ P.vertices := by
      intro g
      rcases member g with h|h <;> omega
    exact ⟨.inl (.inr (by omega)),iff_of_false out (by omega),by omega⟩
  next a =>
    split
    next h =>
      exact ⟨base_in (P:=plug (plug P i 1 hi) i s hi) hi,
        iff_of_true (base_in hi) h,fun _ => rfl⟩
    next l =>
      rw [sites]
      have out : (P.m+2+b,z-2) ∉ P.vertices := by
        intro g
        rcases member g with h|h <;> omega
      exact ⟨.inr (by change P.m+2 ≤ _ ∧ _ < P.m+2+2 ∧ _;omega),
        iff_of_false out l,by omega⟩

theorem chainEdges (hi : i < P.q) (s) (u v : ℕ × ℕ) :
    (double P i s hi).Edge G u v ↔ P.Edge G u v ∨
      ∃ b < 2, ∃ x y, ChainRate.loose (s+1) x y ∧
        u = pathAt P.m i b x ∧ v = pathAt P.m i b y := by
  unfold double
  rw [attachment,attachment]
  change (P.Edge G u v ∨ _) ∨ (∃ a, P.m+2 ≤ a ∧ a < P.m+2+2 ∧ ∃ x y,
    ChainRate.loose s x y ∧ u = node i a x ∧ v = node i a y) ↔ _
  constructor
  · rintro ((e|⟨a,l,h,x,y,⟨n,j,k,p,q,d,g⟩,rfl,rfl⟩)|⟨a,l,h,x,y,⟨n,j,k,p,q,d,g⟩,rfl,rfl⟩)
    · exact .inl e
    · refine .inr ⟨a-P.m,by omega,2-x,2-y,⟨by omega,0,by omega,by omega,by omega,by omega,by omega⟩,?_⟩
      simp only [pathAt,if_pos (by omega : 2-x ≤ 2),if_pos (by omega : 2-y ≤ 2),
        show P.m+(a-P.m)=a by omega,show 2-(2-x)=x by omega,show 2-(2-y)=y by omega,and_self]
    refine .inr ⟨a-(P.m+2),by omega,x+2,y+2,⟨by omega,j+1,by omega,by omega,by omega,by omega,by omega⟩,?_⟩
    rw [farther _ _ _ _ (by omega),farther _ _ _ _ (by omega),
      show P.m+2+(a-(P.m+2))=a by omega,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact ⟨rfl,rfl⟩
  rintro (e|⟨b,hb,x,y,⟨n,j,k,p,q,d,g⟩,rfl,rfl⟩)
  · exact .inl (.inl e)
  by_cases z : j=0
  · exact .inl (.inr ⟨P.m+b,by omega,by omega,2-x,2-y,
      ⟨by omega,0,by omega,by omega,by omega,by omega,by omega⟩,
      if_pos (by omega),if_pos (by omega)⟩)
  exact .inr ⟨P.m+2+b,by omega,by omega,x-2,y-2,
    ⟨by omega,j-1,by omega,by omega,by omega,by omega,by omega⟩,
    farther _ _ _ _ (by omega),farther _ _ _ _ (by omega)⟩

/-- For a pair of T_r versus a pair of T_(r+1), the same graft either
preserves the order or separates the two answers, depending on the site. -/
theorem compareChains (hr : 2 ≤ r) (d : Handle P.q G 2) (h : Eligible P r)
    (cold : ¬ Outside P r) (hi : i < P.q) :
    Rate (double P i (r-1) hi) G (2*r+1) ∧
    Rate (double P i r hi) G (if i < 2 then 2*r+1 else 2*r+2) ∧
    (2 ≤ i → Tendsto (fun k => (value (double P i r hi) G k:ℝ) /
      value (double P i (r-1) hi) G k) atTop (nhds 0)) := by
  let Q := plug P i 1 hi
  obtain ⟨g,k⟩ := update h hi (by omega : 1 ≤ r)
  have quiet : ¬ Outside Q r := fun t => by
    have := (k.mp t).resolve_left cold
    omega
  have a := single (P:=Q) hr d g (i:=i) hi (by omega : r-1 ≤ r)
  rw [indexOfPower,if_neg (by rintro (m|m);exact quiet m;omega)] at a
  have b := oneRoot (P:=Q) hr d g quiet (i:=i) hi
  refine ⟨a,b,fun far => ?_⟩
  rw [if_neg (not_lt.mpr far)] at b
  exact Exact.ratio a b (by omega) (by omega)

theorem threeFour (i : ℕ) (hi : i < 4) :
    Rate (double (strip 3) i 2 hi) line 7 ∧
    Rate (double (strip 3) i 3 hi) line (if i < 2 then 7 else 8) ∧
    (2 ≤ i → Tendsto (fun k => (value (double (strip 3) i 3 hi) line k:ℝ) /
      value (double (strip 3) i 2 hi) line k) atTop (nhds 0)) :=
  compareChains (P:=strip 3) (by decide : 2 ≤ 3) (lineHandle (by decide : 2 < 4))
    (ready (by decide : 2 ≤ 3)).1 (ready (by decide : 2 ≤ 3)).2 hi

end Rainbow.Stem
