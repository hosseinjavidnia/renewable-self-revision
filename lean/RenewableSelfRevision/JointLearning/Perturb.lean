import RenewableSelfRevision.Response.Differential

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S]
open RenewableSelfRevision.Response
variable {Q R U B : Matrix S S ℝ} {a b d t θ : ℝ}

theorem derivative_size (hq : Killed Q) (ht : 0 ≤ t) :
    ‖linearFlow Q U t‖ ≤ ‖U‖ * t := by
  have hh (s : ℝ) (hs : s ∈ uIoc 0 t) : ‖hybrid Q U Q t s‖ ≤ ‖U‖ := by
    rw [uIoc_of_le ht] at hs
    refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (hq.subkernel (sub_nonneg.mpr hs.2)).norm).trans ?_)
    exact (norm_mul_le ..).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hq.subkernel hs.1.le).norm)
  simpa [linearFlow,abs_of_nonneg ht] using
    (intervalIntegral.norm_integral_le_of_norm_le_const hh)

theorem derivative_distance (hq : Killed Q) (hr : Killed R) (ht : 0 ≤ t) :
    ‖linearFlow Q U t - linearFlow R U t‖ ≤ ‖Q-R‖ * ‖U‖ * t^2 := by
  have hh (s : ℝ) (hs : s ∈ uIoc 0 t) :
      ‖hybrid Q U Q t s - hybrid R U R t s‖ ≤ ‖Q-R‖ * ‖U‖ * t := by
    rw [uIoc_of_le ht] at hs
    have hz := sub_nonneg.mpr hs.2
    rw [hybrid,hybrid,show flow Q s * U * flow Q (t-s) - flow R s * U * flow R (t-s) =
      (flow Q s - flow R s) * U * flow Q (t-s) +
      flow R s * U * (flow Q (t-s)-flow R (t-s)) by rw [sub_mul,sub_mul,mul_sub];abel]
    refine (norm_add_le ..).trans ((add_le_add
      ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (hq.subkernel hz).norm).trans ((norm_mul_le ..).trans
          (mul_le_mul_of_nonneg_right (perturb hq hr hs.1.le) (norm_nonneg U)))))
      ((norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hr.subkernel hs.1.le).norm))
        (perturb hq hr hz) (norm_nonneg _) (norm_nonneg _)))).trans_eq (by ring))
  have hi (P : Matrix S S ℝ) : Continuous (hybrid P U P t) :=
    continuous_iff_continuousAt.mpr fun s => (hybrid_deriv ..).continuousAt
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun s => hybrid Q U Q t s - hybrid R U R t s) hh
  rw [intervalIntegral.integral_sub ((hi Q).intervalIntegrable ..)
    ((hi R).intervalIntegrable ..),sub_zero,abs_of_nonneg ht] at he
  exact he.trans_eq (by ring)

structure Paired (b d θ t : ℝ) (A P : ℝ → Matrix S S ℝ) : Prop where
  elapsed : 0 ≤ t
  left : Subkernel (A θ)
  right : Subkernel (P θ)
  first : DifferentiableAt ℝ A θ
  second : DifferentiableAt ℝ P θ
  variation : ‖A θ - P θ‖ ≤ b*t
  tangent : ‖deriv A θ‖ ≤ d*t
  reference : ‖deriv P θ‖ ≤ d*t
  change : ‖deriv A θ - deriv P θ‖ ≤ b*d*t^2

theorem rate_deriv {F : ℝ → Matrix S S ℝ} (hf : HasDerivAt F U θ) (t : ℝ) :
    HasDerivAt (fun x => flow (F x) t) (linearFlow (F θ) U t) θ := by
  rw [←fderiv_flow]
  exact ((differentiable_flow (S:=S) t) _).hasFDerivAt.comp_hasDerivAt θ hf

theorem clock {F : ℝ → Matrix S S ℝ} (hf : HasDerivAt F U θ) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hq : Killed (F θ + a • B)) (hr : Killed (F θ))
    (hb : a*‖B‖ ≤ b) (hd : ‖U‖ ≤ d) :
    Paired b d θ t (fun x => flow (F x + a • B) t) (fun x => flow (F x) t) := by
  have hA := rate_deriv (hf.add_const (a • B)) t
  have hP := rate_deriv hf t
  have he : ‖F θ + a • B - F θ‖ ≤ b := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    exact hb
  refine ⟨ht,hq.subkernel ht,hr.subkernel ht,hA.differentiableAt,hP.differentiableAt,
    (perturb hq hr ht).trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_right he ht),
    ?_,?_,?_⟩
  · rw [hA.deriv]
    exact (derivative_size hq ht).trans (mul_le_mul_of_nonneg_right hd ht)
  · rw [hP.deriv]
    exact (derivative_size hr ht).trans (mul_le_mul_of_nonneg_right hd ht)
  rw [hA.deriv,hP.deriv]
  exact (derivative_distance hq hr ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul he hd (norm_nonneg _) ((norm_nonneg _).trans he))
      (sq_nonneg t))


theorem boundary (h : Subkernel Q) (b d θ : ℝ) :
    Paired b d θ 0 (fun _ => Q) (fun _ => Q) := by
  exact ⟨le_rfl,h,h,differentiableAt_const _,differentiableAt_const _,by simp,by simp,
    by simp,by simp⟩

theorem product_error {A C P D : Matrix S S ℝ} {e f j k : ℝ}
    (hA : ‖A-P‖ ≤ e) (hD : ‖C-D‖ ≤ f) (hP : ‖P‖ ≤ j) (hC : ‖C‖ ≤ k) :
    ‖A*C - P*D‖ ≤ e*k + j*f := by
  rw [show A*C-P*D=(A-P)*C+P*(C-D) by rw [sub_mul,mul_sub];abel]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans (mul_le_mul hA hC (norm_nonneg _) ((norm_nonneg _).trans hA)))
    ((norm_mul_le ..).trans (mul_le_mul hP hD (norm_nonneg _) ((norm_nonneg _).trans hP))))

theorem product_size {A C P D : Matrix S S ℝ} {e f : ℝ}
    (hA : ‖A‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hP : ‖P‖ ≤ e) (hC : ‖C‖ ≤ f) :
    ‖P*D + A*C‖ ≤ e + f :=
  (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hD).trans hP))
    ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans hC)))

variable {A C P D : ℝ → Matrix S S ℝ} {s : ℝ}

theorem Paired.mul (h : Paired b d θ t A P) (k : Paired b d θ s C D) :
    Paired b d θ (t+s) (fun x => A x * C x) (fun x => P x * D x) := by
  have ha := h.first.hasDerivAt.fun_mul k.first.hasDerivAt
  have hp := h.second.hasDerivAt.fun_mul k.second.hasDerivAt
  refine ⟨add_nonneg h.elapsed k.elapsed,h.left.mul k.left,h.right.mul k.right,
    ha.differentiableAt,hp.differentiableAt,?_,?_,?_,?_⟩
  · exact (product_error h.variation k.variation h.right.norm k.left.norm).trans_eq (by ring)
  · rw [ha.deriv,mul_add]
    exact product_size h.left.norm k.left.norm h.tangent k.tangent
  · rw [hp.deriv,mul_add]
    exact product_size h.right.norm k.right.norm h.reference k.reference
  rw [ha.deriv,hp.deriv,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add
    (product_error h.change k.variation h.reference k.left.norm)
    (product_error h.variation k.change h.right.norm k.tangent)).trans_eq (by ring))

def readout (ν f : S → ℝ) : Matrix S S ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun P => payoff ν P f
    map_add' := by
      intro A B
      simp [payoff,Matrix.add_mulVec,mul_add,sum_add_distrib]
    map_smul' := by
      intro r A
      simp [payoff,Matrix.smul_mulVec,mul_left_comm r,Finset.mul_sum] }

structure Scalar (ε δ G θ : ℝ) (N P : ℝ → ℝ) : Prop where
  left : DifferentiableAt ℝ N θ
  right : DifferentiableAt ℝ P θ
  variation : |N θ - P θ| ≤ ε
  tangent : |deriv N θ| ≤ G
  reference : |deriv P θ| ≤ G
  change : |deriv N θ - deriv P θ| ≤ δ

theorem Paired.event (h : Paired b d θ t A P) {ν f : S → ℝ} (hn : Law ν)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    Scalar (b*t) (b*d*t^2) (d*t) θ
      (fun x => payoff ν (A x) f) (fun x => payoff ν (P x) f) := by
  have hA : HasDerivAt (fun x => payoff ν (A x) f) (payoff ν (deriv A θ) f) θ :=
    (readout ν f).hasFDerivAt.comp_hasDerivAt θ h.first.hasDerivAt
  have hP : HasDerivAt (fun x => payoff ν (P x) f) (payoff ν (deriv P θ) f) θ :=
    (readout ν f).hasFDerivAt.comp_hasDerivAt θ h.second.hasDerivAt
  have bound (T : Matrix S S ℝ) : |payoff ν T f| ≤ ‖T‖ := by
    have hz : payoff ν 0 f = 0 := (readout ν f).map_zero
    simpa [hz] using payoff_norm (P:=T) (R:=0) hn hf
  refine ⟨hA.differentiableAt,hP.differentiableAt,(payoff_norm hn hf).trans h.variation,
    ?_,?_,?_⟩
  · rw [hA.deriv];exact (bound _).trans h.tangent
  · rw [hP.deriv];exact (bound _).trans h.reference
  rw [hA.deriv,hP.deriv]
  exact (payoff_norm hn hf).trans h.change


end RenewableSelfRevision.JointLearning
