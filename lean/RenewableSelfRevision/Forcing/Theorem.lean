import RenewableSelfRevision.Forcing.Equality
import RenewableSelfRevision.Reversal.StrokeLimit

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Reversal Sensitivity Transport

variable {S A V : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype V]
  {M : Block S A} {R : Routes M.eigen.law V} {W : S → A → ℝ} {a θ f : ℝ} {o : S}

theorem scale (C : Calibrated M M θ W) (o : S) :
    covariance W W o M.eigen.law = θ^2 *
        covariance (C.toMatch.likelihood o) (C.toMatch.likelihood o) o M.eigen.law := by
  refine (Reversal.measured o θ 0 (fun i => -(θ*C.correction o i)) ?_).2
  intro i x hp
  rw [C.identity o i x hp,div_self M.eigen.pos.ne',log_one]
  have := C.positive
  field_simp
  ring

omit [Fintype S] [Nonempty S] in
theorem identified (C : Calibrated M M θ W)
    (hf : 0 < f) :
    ∃! a, 0 < a ∧ f = Opposed.minimum θ a := by
  obtain ⟨a,⟨ha,hp⟩,hu⟩ := exists_price (div_pos hf C.positive)
  have ht := C.positive
  have hh (t : ℝ) : price t = f/θ ↔ f = Opposed.minimum θ t := by
    rw [eq_div_iff ht.ne',price,bias,Opposed.minimum]
    constructor <;> intro hx <;> linarith
  exact ⟨a,⟨ha,(hh a).mp hp⟩,fun b hb => hu b ⟨hb.1,(hh b).mpr hb.2⟩⟩

theorem variance_bound (C : Calibrated M M θ W) (hr : Swaps C.toMatch)
    (ha : 0 < a) (he : M.localMean W o = Opposed.minimum θ a) :
    (θ*a)^2 / cosh (a/2)^2 ≤ covariance W W o M.eigen.law ∧
    (covariance W W o M.eigen.law = (θ*a)^2 / cosh (a/2)^2 ↔
      ∀ i x, 0 < M.p i x → |C.toMatch.likelihood o i x| = a) := by
  have hs : C.toMatch.KL o = price a := by
    rw [C.feed,div_self M.eigen.pos.ne',log_one,zero_add,Opposed.minimum,mul_assoc] at he
    exact (mul_right_inj' C.positive.ne').mp he
  rw [scale C o,mul_pow,mul_div_assoc,mul_le_mul_iff_right₀ (pow_pos C.positive 2),
    mul_right_inj' (pow_pos C.positive 2).ne']
  have hb := bound o hr ha hs
  exact ⟨hb.1,hb.2,attained o ha⟩

/-- Finite measured mean, not a perturbation about equilibrium.
C is the matched reference word law. The survival experiment keeps the actual
ordered transfers of all routes other than the one identified work line too. -/
theorem envelope (C : Calibrated M M θ W) (hr : Swaps C.toMatch)
    (h : Work M R o W f) (hi : h.Isolated)
    (he : f = M.localMean W o) (ha : 0 < a) (hp : f = Opposed.minimum θ a) :
    ∃ L, Tendsto (fun B => loss M R o B / (θ*f)) atTop (𝓝 L) ∧
      (π^2/4)*(a/sinh a) ≤ L ∧
      (L = (π^2/4)*(a/sinh a) ↔
        ∀ i x, 0 < M.p i x → |C.toMatch.likelihood o i x| = a) := by
  have hb := variance_bound C hr ha (he.symm.trans hp)
  have ht := C.positive
  have hc := cosh_pos (a/2)
  have hf : 0 < f := by rw [hp]; exact mul_pos (mul_pos ht ha) (bias_pos ha)
  have hv : 0 < covariance W W o M.eigen.law := lt_of_lt_of_le (by positivity) hb.1
  refine ⟨_,(h.limit he hv hi).div_const (θ*f),?_⟩
  have heq : π^2/4*(a/sinh a) = π^2*((θ*a)^2 / cosh (a/2)^2)/8/(θ*f) :=
    by rw [hp,Opposed.finite_ratio ht ha.ne']
  have hm : StrictMono (fun x : ℝ => π^2*x/8/(θ*f)) := by
    intro x y hh
    exact div_lt_div_of_pos_right (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hh (by positivity)) (by norm_num)) (mul_pos ht hf)
  rw [heq]
  exact ⟨hm.monotone hb.1,hm.injective.eq_iff.trans hb.2⟩

/-- The selected two-stroke experiment gives equality at every prescribed
positive feed, temperature and success mass. -/
theorem sharp {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (ht : 0 < θ) (hf : 0 < f) :
    ∃ a, 0 < a ∧ f = Opposed.minimum θ a ∧
      Swaps (Opposed.balanced hr ht a).toMatch ∧
      (Opposed.P hr a).localMean (Opposed.work θ a) () = f ∧
      Tendsto (fun B => B^2 * log (r / factor
        (survival (Opposed.P hr a) (Opposed.R hr θ a) () B)) / (θ*f)) atTop
        (𝓝 ((π^2/4)*(a/sinh a))) := by
  obtain ⟨a,⟨ha,hp⟩,_⟩ := exists_price (div_pos hf ht)
  have he : f = Opposed.minimum θ a := by
    rw [eq_div_iff ht.ne',price,bias] at hp
    unfold Opposed.minimum
    linarith
  refine ⟨a,ha,he,?_,(Opposed.measured hr a).1.trans he.symm,?_⟩
  · intro i x _
    cases x <;> rfl
  rw [he]
  exact Opposed.loss_limit hr ht ha.ne'

end RenewableSelfRevision.Forcing
