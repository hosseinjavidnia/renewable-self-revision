import RenewableSelfRevision.Admission.Intervals
noncomputable section
namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Predictor RenewableSelfRevision.Learning Set Real Filter Topology
open scoped Classical
variable (P : Plan)

abbrev Runs (n : ℕ) := Fin 5 → Bits n

def readBox {n : ℕ} (u : Runs n) (r : ℚ) : Set Param :=
  {v | ∀ i, |frequency (u i)-v i| ≤ r}

def calibrates {n : ℕ} (v : Param) (η : ℝ) (u : Runs n) :=
  ∀ i, |frequency (u i)-v i| ≤ fixedRadius η 1 n

def available {n : ℕ} (x : Bits P.n) (p ξ : ℝ) (u : Runs n) (r : ℚ) :=
  proved P x p ξ (readBox u r) ∧ ∀ v ∈ readBox u r, safe v

theorem finite_calibration {p b ξ : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hξ : 0 < ξ)
    (h : ∀ x, usual P x → direct p (epoch P) < actual P x p b) (η : ℝ) :
    ∃ r : ℚ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ u : Runs n, calibrates (reference b) η u →
      reference b ∈ readBox u r ∧ ∀ x, usual P x → available P x p ξ u r := by
  obtain ⟨d,hd,hh,hs⟩ := box P hp hξ h
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show (0:ℝ) < d/2 by positivity)
  refine ⟨r,by exact_mod_cast hr,?_⟩
  filter_upwards [(fixed_shrinks η 1).eventually (gt_mem_nhds hr)] with n hn
  intro u hu
  have hc : reference b ∈ readBox u r := fun j => (hu j).trans hn.le
  have hs' : readBox u r ⊆ Metric.ball (reference b) d := by
    intro v hv
    rw [Metric.mem_ball,dist_eq_norm]
    apply lt_of_le_of_lt _ (show (r:ℝ)+r < d by linarith)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact (abs_sub_le _ (frequency (u i)) _).trans (add_le_add
      (by rw [abs_sub_comm];exact hv i) (hc i))
  refine ⟨hc,fun x hx => ⟨?_,fun v hv => hs v (hs' hv)⟩⟩
  obtain ⟨l,u',hl,ht⟩ := hh x hx
  exact ⟨l,u',hl,fun v hv => ht v (hs' hv)⟩

def training (v : Param) (n : ℕ) (u : Runs n) := ∏ i, coins n (v i) (u i)

theorem training_law (v : Param) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Law (training v n) := by
  refine ⟨fun u => Finset.prod_nonneg (fun i _ => (coins_law n (hv i)).nn (u i)),?_⟩
  unfold training
  rw [← Fintype.prod_sum (fun i => coins n (v i))]
  simp only [fun i => (coins_law n (hv i)).sum, Finset.prod_const_one]

theorem calibrated_mass {v : Param} (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    {η : ℝ} (hη : η ∈ Ioc (0:ℝ) 1) {n : ℕ} (hn : 0 < n) :
    1-5*η ≤ ∑ u : Runs n, if calibrates v η u then training v n u else 0 := by
  let f := fun i : Fin 5 => fun z : Bits n =>
    if |frequency z-v i| ≤ fixedRadius η 1 n then coins n (v i) z else 0
  have hl (i : Fin 5) : 1-η ≤ ∑ z, f i z := by
    have hg := fixed_coins_floor (hv i) hn (le_refl 1) hη (le_refl 1)
      (f:=fun z => if |frequency z-v i| ≤ fixedRadius η 1 n then 1 else 0)
      (fun z => by dsimp; split <;> simp) (fun z h => by dsimp; rw [if_pos h])
    simpa [f,expectation,mul_ite] using hg
  have hs (u : Runs n) : (if calibrates v η u then training v n u else 0) = ∏ i, f i (u i) := by
    by_cases h : calibrates v η u
    · simp [h,training,f,show ∀ i, |frequency (u i)-v i| ≤ fixedRadius η 1 n from h]
    rw [if_neg h]
    unfold calibrates at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hi])).symm
  simp_rw [hs]
  rw [←Fintype.prod_sum f]
  refine le_trans ?_ (Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr hη.2) (fun i _ => hl i))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hw := one_add_mul_le_pow (show (-2:ℝ) ≤ -η by linarith [hη.2]) 5
  norm_num at hw
  simpa [sub_eq_add_neg] using hw

end RenewableSelfRevision.Admission
