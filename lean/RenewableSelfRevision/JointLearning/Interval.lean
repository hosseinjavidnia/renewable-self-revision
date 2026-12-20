import RenewableSelfRevision.JointLearning.Schedule

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Latches RenewableSelfRevision.Predictor RenewableSelfRevision.Commit
variable (B : Tank) {r k q h d g t p : ℝ}

def changed (r k h d g a b t x : ℝ) (i : Fin 4) :=
  baseline (B.model (r+x*a) (k+x*b) h d g a b) i t

def mixedSetting (r k h d g t q p a b x : ℝ) (i : Fin 4) :=
  blend p (changed B r (k+q) h d g a b t x i)
    (changed B r (k+ -q) h d g a (-b) t x i)

theorem smooth {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (L : A →L[ℝ] ℝ) (Q R : A) (t : ℝ) :
    ContDiff ℝ 3 (fun x : ℝ => response L (Q+x • R) t) := by
  have hc : ContDiff ℝ 3 (NormedSpace.exp ℝ : A → A) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic x).contDiffAt
  exact L.contDiff.comp (hc.comp (contDiff_const.smul
    (contDiff_const.add (contDiff_id.smul contDiff_const))))

theorem one_column' {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {C : ℝ} (L : A →L[ℝ] ℝ) (Q R : A)
    (ht : 0 < t) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, f x = response L (Q+x • R) t)
    (he : ∀ x ∈ Icc (-t) t, |iteratedDeriv 3 f x| ≤ C) :
    |(f t-f (-t))/(2*t) - responseSlope L Q R t| ≤ C*t^2/6 := by
  have hh : ContDiff ℝ 3 f := (funext hf).symm ▸ smooth L Q R t
  have hs : responseSlope L Q R t = deriv f 0 :=
    congrArg (fun u : ℝ → ℝ => deriv u 0) (funext hf).symm
  rw [hs]
  exact central_bias ht hh he

theorem one_column {a b C : ℝ} (i : Fin 4) (ht : 0 < t)
    (he : ∀ x ∈ Icc (-t) t, |iteratedDeriv 3
      (fun z => changed B r k h d g a b t z i) x| ≤ C) :
    |(changed B r k h d g a b t t i - changed B r k h d g a b t (-t) i) /
      (2*t) - physicalRow (B.model r k h d g a b) i t| ≤ C*t^2/6 := by
  let D := B.model r k h d g a b
  refine one_column' (readMargin D i) D.Q D.R ht (fun z => changed B r k h d g a b t z i) ?_ he
  intro x
  change response (readMargin D i) (B.dynamics (r+x*a) (k+x*b) h d g) _ = _
  rw [B.affine]; rfl

theorem two_columns {M : ℝ} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ W : ℝ in atTop, ∀ B : Tank,
      ∀ r k h d g a b q p : ℝ, p ∈ Icc (0:ℝ) 1 →
      Tank.majorant r (k+q) h d g a b ≤ M →
      Tank.majorant r (k+ -q) h d g a (-b) ≤ M →
      let t := Scaling.forecast W
      let F := mixedSetting B r k h d g t q p a b
      let J := mixedColumn B r k h d g t q p a b
      ∀ i, |(F t i-F (-t) i)/(2*t)-J i| ≤ C*t^2/6 := by
  obtain ⟨C,hC,hc⟩ := Tank.third_response hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_ge_atTop (1:ℝ)] with W hw hp'
  intro B r k h d g a b q p hp h₁ h₂ t F J i
  have hw' : 0 < W := by linarith
  have ht : 0 < t := by unfold t Scaling.forecast;positivity
  have hu : t ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ hp') |>.trans
    (by norm_num)
  have he (y : ℝ) (hy : y ∈ Icc (-t) t) : |y| ≤ 1 := (abs_le.mpr hy).trans hu
  have hb : C*t^3 ≤ C := mul_le_of_le_one_right hC.le (pow_le_one₀ ht.le hu)
  have hA := one_column (r:=r) (k:=k+q) (h:=h) (d:=d) (g:=g) (a:=a) (b:=b) B i ht
    (fun x hx => (hw B _ _ _ _ _ _ _ h₁ i x (he x hx)).trans hb)
  have hB := one_column (r:=r) (k:=k+ -q) (h:=h) (d:=d) (g:=g) (a:=a) (b:=-b) B i ht
    (fun x hx => (hw B _ _ _ _ _ _ _ h₂ i x (he x hx)).trans hb)
  convert convex_error hp hA hB using 2
  unfold F mixedSetting J mixedColumn blend
  ring






theorem scaled_paid {t C e : ℝ} (ht : 0 < t)
    {F : ℝ → Fin 4 → ℝ} {J xp xm : Fin 4 → ℝ}
    (hJ : ∀ i, |(F t i-F (-t) i)/(2*t)-J i| ≤ C*t^2/6)
    (hp : ∀ i, |xp i - F t i| ≤ e) (hm : ∀ i, |xm i-F (-t) i| ≤ e)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i ≤ 1) :
    |gradient w (fun i => (xp i - xm i)/(2*t)) - gradient w J| ≤ e/t+C*t^2/6 := by
  have he (i : Fin 4) : |(xp i-xm i)/(2*t)-J i| ≤ e/t+C*t^2/6 := by
    refine (abs_sub_le _ ((F t i-F (-t) i)/(2*t)) _).trans (add_le_add ?_ (hJ i))
    rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*t),
      div_le_div_iff₀ (by positivity) ht]
    have h : |xp i-xm i-(F t i-F (-t) i)| ≤ e+e := by
      rw [show xp i-xm i-(F t i-F (-t) i)=xp i-F t i-(xm i-F (-t) i) by ring]
      exact (abs_sub ..).trans (add_le_add (hp i) (hm i))
    exact (mul_le_mul_of_nonneg_right h ht.le).trans_eq (by ring)
  have hk := weighted_error w _ _ (fun _ => e/t+C*t^2/6) hw he
  rw [←Finset.sum_mul] at hk
  exact hk.trans (mul_le_of_le_one_left ((abs_nonneg _).trans (he 0)) hs)

theorem covered_signs {M G δ : ℝ} (hM : 0 < M) (hg : 0 < G) (hd : 0 < δ) :
    ∃ C > (0:ℝ), ∀ᶠ W : ℕ in atTop, ∀ B : Tank,
      ∀ r k h d g a b q p s : ℝ, p ∈ Icc (0:ℝ) 1 → |s|=1 →
      Tank.majorant r (k+q) h d g a b ≤ M →
      Tank.majorant r (k+ -q) h d g a (-b) ≤ M →
      let t := Scaling.forecast W
      let F := mixedSetting B r k h d g t q p a b
      let J := mixedColumn B r k h d g t q p a b
      let e := radius δ ((W^12:ℕ):ℝ)
      let E := priceRadius W C
      ∀ xp xm : Fin 4 → ℝ, (∀ i, |xp i - F t i| ≤ e) → (∀ i, |xm i-F (-t) i| ≤ e) →
      ∀ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) → (∑ i,w i) ≤ 1 → G/(W:ℝ)^3 ≤ s*gradient w J →
      ∀ z, |z - gradient w (fun i => (xp i - xm i)/(2*t))| ≤ conservative W →
        |z-gradient w J| ≤ E ∧ E < s*z := by
  obtain ⟨C,hC,hc⟩ := two_columns hM
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hc,precision hd hg C,
    eventually_gt_atTop 0] with W hw he h0
  intro B r k h d g a b q p s hp hs h1 h2 t F J e E xp xm hx hy w hw' hsum hsg z hz
  have hh : 0 < t := by unfold t Scaling.forecast;positivity
  have hb := scaled_paid hh (hw B r k h d g a b q p hp h1 h2) hx hy w hw' hsum
  have hu : |z-gradient w J| ≤ E := by
    refine (abs_sub_le _ _ _).trans ((add_le_add hz hb).trans ?_)
    unfold E priceRadius
    rw [add_comm]
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right he.1 hh.le) le_rfl) le_rfl
  exact ⟨hu, by linarith [Scaling.signed_error hu hs, show 2*E < G/(W:ℝ)^3 from he.2.2]⟩


end RenewableSelfRevision.JointLearning
