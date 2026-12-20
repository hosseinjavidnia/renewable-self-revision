import RenewableSelfRevision.Reversal.Physical

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Filter Topology Markov Markov.Law Perron Perron.Block Sensitivity Transport
open scoped Classical

variable {S A V : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype V]
  {M N : Block S A} {o : S} {W : S → A → ℝ} {a θ : ℝ} {J : S → A → ℝ}

/-- Absorb any deterministic state increment in the experiment's
calibration before transposing the pressure matrix. -/
def Calibrated.reciprocal (C : Calibrated M M θ W)
    (hh : ∀ i x, 0 < M.p i x → J (C.rev (i,x)).1 (C.rev (i,x)).2 = -J i x)
    (φ : S → ℝ) (hw : ∀ i x, 0 < M.p i x → W i x = θ*a*J i x + φ i - φ (M.dest i x)) :
    Reciprocal M J a where
  toMatch := C.toMatch
  φ i := C.potential i + φ i / θ
  odd := hh
  ratio i x hx := by
    rw [C.ratio i x hx]
    dsimp only
    rw [hw _ _ hx]
    have h := C.positive
    field_simp
    ring

def retains (M : Block S A) (o : S) (R : Routes M.eigen.law V) :=
  IsLUB ((fun B => factor (survival M R o B)) '' Set.Ici 0) M.eigen.root

theorem signed (R : ℝ → Routes M.eigen.law V) (h : ∀ f, Work M (R f) o W f) :
    IsLeast {f | retains M o (R f)} (M.localMean W o) ∧
    IsLeast {f | 0 ≤ f ∧ retains M o (R f)} (max 0 (M.localMean W o)) := by
  exact ⟨⟨(h _).retains.mpr le_rfl,fun _ hu => (h _).retains.mp hu⟩,
    ⟨⟨le_max_left _ _,(h _).retains.mpr (le_max_right _ _)⟩,
      fun _ hu => max_le hu.1 ((h _).retains.mp hu.2)⟩⟩

namespace Forcing
variable {P : ℝ → Block S A} {W : ℝ → S → A → ℝ}
  (o : S) (h : Forcing P J θ W) (R : ∀ a, Routes (P a).eigen.law V)
include h

theorem double_limit (hv : 0 < variance P J o 0)
    (hs : ∀ᶠ a in 𝓝[≠] 0, ∃ l : Work (P a) (R a) o (W a) (feed P W o a), l.Isolated) :
    let ratio := fun a B => loss (P a) (R a) o B / (θ * feed P W o a)
    (∀ᶠ a in 𝓝[≠] 0, 0 < feed P W o a ∧ 0 < noise P W o a ∧
      Tendsto (ratio a) atTop (𝓝 ((π^2*noise P W o a/8)/(θ * feed P W o a)))) ∧
    Tendsto (fun a => limUnder atTop (ratio a)) (𝓝[≠] 0) (𝓝 (π^2/4)) := by
  intro ratio
  have he : ∀ᶠ a in 𝓝[≠] 0, 0 < feed P W o a ∧ 0 < noise P W o a ∧
      Tendsto (ratio a) atTop (𝓝 ((π^2*noise P W o a/8)/(θ * feed P W o a))) := by
    filter_upwards [h.active o hv,hs] with a ha hu
    obtain ⟨l,hl⟩ := hu
    exact ⟨ha.1,ha.2,(l.limit rfl ha.2 hl).div_const _⟩
  exact ⟨he,(h.ratio o hv).congr' (he.mono fun _ ha => ha.2.2.limUnder_eq.symm)⟩

end Forcing
end RenewableSelfRevision.Reversal
