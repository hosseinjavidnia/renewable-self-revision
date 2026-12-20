import RenewableSelfRevision.Nonlinear.Euler

/-! A uniform bound on the cumulative driver at payment times controls
the reflected grid values. Only one oscillation allowance enters for
missing extrema in the continuous history. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {n : ℕ} {Δ ω d : ℝ}
  {b : (κ → ℝ) → (κ → ℝ)} {t : ℕ → Time T} {q : ℕ → ℕ}
  {z y : ℕ → κ → ℝ} {p : Path κ T} {x : κ → ℝ}

def Osc (p : Path κ T) (Δ ω : ℝ) :=
  ∀ r s : Time T, dist r s ≤ Δ → dist (p r) (p s) ≤ ω

def Mesh (n : ℕ) (t : ℕ → Time T) (q : ℕ → ℕ) (Δ : ℝ) :=
  ∀ j < n, (t (j+1)).val - (t (q j)).val ≤ Δ

theorem coord {v u : κ → ℝ} (h : dist v u ≤ d) (r : κ) : |v r-u r| ≤ d :=
  (Real.dist_eq ..).symm.trans_le ((dist_le_pi_dist _ _ r).trans h)

theorem osc_exists (p : Path κ T) (hω : 0 < ω) : ∃ Δ > 0, Osc p Δ ω := by
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.continuous) ω hω
  exact ⟨δ/2,half_pos hd,fun _ _ he => (h (he.trans_lt (half_lt_self hd))).le⟩

namespace Euler
variable (h : Euler n b t q z y) {j : ℕ}
include h

omit [Fintype κ] in
theorem mesh_distance (hm : Mesh n t q Δ) (hj : j < n)
    (s : Time T) (hl : t j ≤ s) (hu : s ≤ t (j+1)) :
    dist (t (q j)) s ≤ Δ := by
  have hh : (t (q j)).val ≤ s.val :=
    (h.ordered (h.past j hj) hj.le).trans hl
  rw [dist_comm,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hh)]
  linarith [show s.val ≤ (t (j+1)).val from hu,hm j hj]

omit [Fintype κ] in
theorem near (hm : Mesh n t q Δ) (hd : 0 ≤ Δ) (hj : j ≤ n)
    (s : Time T) (hs : s ≤ t j) :
    ∃ i ≤ j, dist (t i) s ≤ Δ := by
  rcases h.cover hj s hs with ⟨i,hi,hl,hu⟩ | rfl
  · have hip := h.past i (hi.trans_le hj)
    exact ⟨q i,hip.trans hi.le,h.mesh_distance hm (hi.trans_le hj) _
      hl hu⟩
  · exact ⟨j,le_rfl,by simpa using hd⟩

theorem compare (hm : Mesh n t q Δ) (hd : 0 ≤ Δ) (hj : j ≤ n)
    (hp : Osc p Δ ω) (hω : 0 ≤ ω)
    (hz : ∀ i ≤ j, dist (drive b t q z y i) (p (t i)) ≤ d) (x : κ → ℝ) :
    dist (y j) (reflect x p (t j)) ≤ dist (y 0) x + 2*d + ω := by
  have hn := dist_nonneg.trans (hz j le_rfl)
  refine (dist_pi_le_iff (by positivity)).mpr fun r => ?_
  have hi := abs_le.mp (coord (le_refl (dist (y 0) x)) r)
  have he := abs_le.mp (coord (hz j le_rfl) r)
  rw [Real.dist_eq,abs_le]
  constructor
  · have hl := (h.le_iff hj r _).mp le_rfl
    have hu : reflect x p (t j) r ≤ y j r + (dist (y 0) x + 2*d + ω) := by
      refine (reflect_le _ _ _ _ _).mpr ⟨by linarith [hl.1],?_⟩
      intro s hs
      obtain ⟨i,hij,his⟩ := h.near hm hd hj s hs
      linarith [hl.2 i hij,abs_le.mp (coord (hz i hij) r),abs_le.mp (coord (hp _ _ his) r)]
    linarith
  · have hl := (reflect_le x p (t j) r _).mp le_rfl
    have hu : y j r ≤ reflect x p (t j) r + (dist (y 0) x + 2*d + ω) := by
      refine (h.le_iff hj r _).mpr ⟨by linarith [hl.1],?_⟩
      intro i hij
      linarith [hl.2 _ (h.ordered hij hj),abs_le.mp (coord (hz i hij) r)]
    linarith

end Euler
end RenewableSelfRevision.Nonlinear
