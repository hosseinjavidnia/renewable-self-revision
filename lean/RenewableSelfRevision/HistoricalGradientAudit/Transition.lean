import RenewableSelfRevision.HistoricalGradientAudit.Batch

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Module
open scoped ENNReal NNReal RealInnerProductSpace
variable {I D : Type*} [Fintype I] [Fintype D]
    {J K A : V D →L[ℝ] V I} {α ε δ r γ σ b h L B M η G t ξ : ℝ} {u v g : V D}

variable [DecidableEq I] {J' K' : V D →L[ℝ] V I}

theorem usesBoth {L' e : ℝ} (k : I) (E : I → ℝ)
    (hc : Ready J K δ r) (he : ‖J'-K'‖ ≤ ε) (hη : 0 < η)
    (ha : g = gate K r (row K' k)) (hu : u = η • g)
    (he' : |e| ≤ L'/2*‖u‖^2) (hE : ∀ i, |E i| ≤ L/2*‖u‖^2) :
    η*‖g‖*(‖g‖-ε)-L'/2*η^2*‖g‖^2 ≤ J' u k+e ∧
    ∀ i, |J u i+E i| ≤ 2*δ*η*‖g‖+L/2*η^2*‖g‖^2 := by
  have hn : ‖u‖ = η*‖g‖ := by rw [hu,norm_smul,Real.norm_eq_abs,abs_of_pos hη]
  have hQ := hc.2.2.1
  constructor
  · rw [← rowAction,hu,ha]
    apply HistoricalFormation.gain hQ hη (forceError he k)
    rw [hn,mul_pow,ha] at he'
    linarith
  intro i
  have hl := hc.2.2.2.2 u
  have hfix : gate K r u = u := by rw [hu,ha,map_smul,hQ.fixed]
  rw [hfix] at hl
  have hi := hE i
  apply (abs_add_le ..).trans
  apply (add_le_add ((coord _ _).trans hl) hi).trans
  rw [hn]
  exact le_of_eq (by ring)

theorem noEstimatedGain {e : ℝ} (k : I) (he : ‖J'-K'‖ ≤ ε)
    (ha : gate K r (row K' k) = 0) (hx : gate K r u = u) (hu : ‖u‖ ≤ G)
    (hy : |e| ≤ L/2*G^2) :
    K' u k = 0 ∧ |J' u k| ≤ G*ε ∧ |J' u k+e| ≤ G*ε+L/2*G^2 := by
  have hQ : Learning.Projector (gate K r) := orthogonal _
  have hz : K' u k = 0 := by
    rw [← rowAction,← hx,← hQ.adj,ha,inner_zero_left]
  have hl := HistoricalFormation.invisible hQ hx hu (forceError he k) ha hy
  rw [rowAction] at hl
  have he1 := (coord ((J'-K') u) k).trans ((J'-K').le_of_opNorm_le he u)
  change |J' u k-K' u k| ≤ ε*‖u‖ at he1
  rw [hz,sub_zero] at he1
  refine ⟨hz,he1.trans ?_,hl⟩
  rw [mul_comm G ε]
  exact mul_le_mul_of_nonneg_left hu ((norm_nonneg _).trans he)

omit [DecidableEq I] in
theorem trueFixed (J : V D →L[ℝ] V I) (x : V D) : gate J 0 x = x ↔ J x = 0 := by
  rw [gate,Submodule.starProjection_eq_self_iff,nullspace]
  rfl

theorem ceiling (J J' : V D →L[ℝ] V I) (k : I) (hg : 0 ≤ G) :
    IsGreatest {y : ℝ | ∃ x : V D, J x = 0 ∧ ‖x‖ ≤ G ∧ y = J' x k}
      (G*‖gate J 0 (row J' k)‖) := by
  have hQ : Learning.Projector (gate J 0) := orthogonal _
  constructor
  · by_cases hz : gate J 0 (row J' k) = 0
    · exact ⟨0,by simp,by simpa,by simp [hz]⟩
    let a := gate J 0 (row J' k)
    have hp : 0 < ‖a‖ := norm_pos_iff.mpr hz
    refine ⟨(G/‖a‖) • a,(trueFixed _ _).mp ?_,?_,?_⟩
    · rw [map_smul,show gate J 0 a = a from hQ.fixed _]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
    rw [← rowAction,real_inner_smul_right,show ⟪row J' k,a⟫ = ‖a‖^2 from hQ.energy _]
    change G*‖a‖ = _
    field_simp
  rintro _ ⟨x,hx,hu,rfl⟩
  rw [← rowAction]
  exact (le_abs_self _).trans (HistoricalFormation.conflict hQ ((trueFixed _ _).mpr hx) hu)

theorem maskedDirections {ι : Type*} (S : Set ι) {x : ι} (hx : x ∉ S) :
    ∃ f g : ι → ℝ, EqOn f g S ∧ |f x-g x| = 1 := by
  classical
  refine ⟨fun _ => 0,fun j => if j=x then 1 else 0,fun j hj => ?_,by norm_num⟩
  have h : j ≠ x := fun he => hx (he ▸ hj)
  simp [h]

theorem quadraticException {t : ℝ} (ht : t ≠ 0) :
    let a : ℝ → ℝ := fun x => 1+x^2
    HasDerivAt a 0 0 ∧ (∀ x, HasDerivAt a (2*x) x) ∧
      0 < a t-a 0 ∧ |a t-a 0-0*t| = (2:ℝ)/2*t^2 := by
  dsimp only
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add (1:ℝ)
  exact ⟨by simpa using hd 0,hd,by simp [sq_pos_of_ne_zero ht],by simp⟩

end RenewableSelfRevision.HistoricalGradientAudit
