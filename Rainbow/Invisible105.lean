import Rainbow.Balls105

open Finset Filter
namespace Rainbow.Stem
open Spectrum Profile Ranks Substitution
variable {r d : ℕ}

lemma ready (hr : 2 ≤ r) : Eligible (strip r) r ∧ ¬ Outside (strip r) r :=
  fresh hr (by decide : 2 < 4) (by intro a _ _;dsimp;omega)

lemma shortEnd (hr : 2 ≤ r) {i : ℕ} (p : i=1 ∨ i=2) (hi : i < (strip r).q) :
    ¬ ∃ D, Frame (plug (strip r) i r hi) line (range 4) D r := by
  let P := plug (strip r) i r hi
  have tree : Tree P.q line := (lineHandle (by decide : 2 < 4)).toTree
  apply noFrame (P:=P) tree (i:=3) (by exact (by decide : 3 < 4))
  · rintro ⟨a,_,_,_,_,m,_,h,_⟩
    simp only [P,plug,strip,source] at m h
    split_ifs at m h <;> omega
  intro a ha b hb u v
  change a < 4 at ha
  change b < 4 at hb
  unfold line at u v
  omega

noncomputable def left (r : ℕ) := plug (strip r) 1 r (by exact (by decide : 1 < 4))
noncomputable def right (r : ℕ) := plug (strip r) 2 r (by exact (by decide : 2 < 4))

/-- The same input, the same context, and isomorphic induced neighbourhoods.
Neither output meets the earlier closed-component criterion at depth r. -/
theorem invisible (hr : 2 ≤ r) (dr : d < r) :
    LocalIso ((strip r).Edge line) (base 1) (base 2) d mirror ∧
    Graph.Connected ((strip r).Edge line) (strip r).vertices ∧
    Two (strip r).vertices ((strip r).Edge line) ∧
    ¬ Equivalent (strip r) line r 1 2 ∧
    (¬ ∃ D, Frame (left r) line (range 4) D r) ∧
    (¬ ∃ D, Frame (right r) line (range 4) D r) ∧
    Rate (strip r) line (2*r+1) ∧
    Rate (left r) line (2*r+1) ∧ Rate (right r) line (2*r+2) ∧
    HasPower (right r).vertices ((right r).Edge line) (2-1/power (2*r+1)) ∧
    Tendsto (fun k => (value (right r) line k:ℝ)/value (left r) line k) atTop (nhds 0) := by
  obtain ⟨e,k⟩ := ready hr
  have b : Handle (strip r).q line 2 := lineHandle (by decide : 2 < 4)
  have c := classify hr b e
  have u : 1 < (strip r).q := by change _ < 4;decide
  have v : 2 < (strip r).q := by change _ < 4;decide
  exact ⟨localIso dr,c.1,c.2.1,
    fun g => (by decide : ¬ 2 ≤ 1) (((equivalence hr b e u v).mp g).resolve_left k |>.mpr le_rfl),
    shortEnd hr (.inl rfl) u,shortEnd hr (.inr rfl) v,
    splitRate hr b e k u v (by decide) le_rfl⟩

theorem anyRadius (d : ℕ) :
    ∃ r, 2 ≤ r ∧ LocalIso ((strip r).Edge line) (base 1) (base 2) d mirror ∧
      Tendsto (fun k => (value (right r) line k:ℝ)/value (left r) line k) atTop (nhds 0) := by
  obtain ⟨h,_,_,_,_,_,_,_,_,_,g⟩ := invisible (r:=d+2) (by omega) (d:=d) (by omega)
  exact ⟨_,by omega,h,g⟩

end Rainbow.Stem
