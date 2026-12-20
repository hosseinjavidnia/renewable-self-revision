import RenewableSelfRevision.HistoricalGradientAudit.Batch
import RenewableSelfRevision.HistoricalFormation.Windows

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Module
open scoped ENNReal NNReal RealInnerProductSpace
variable {I D : Type*} [Fintype I] [Fintype D]
    {J K A : V D →L[ℝ] V I} {α ε δ r γ σ b h L B M η G t ξ : ℝ} {u v g : V D}

def retainedFraction (Q : V D →L[ℝ] V D) (g : V D) :=
  if g = 0 then (0:ℝ) else ‖Q g‖^2/‖g‖^2

theorem compatibility {Q : V D →L[ℝ] V D} (hQ : Learning.Projector Q)
    (hg : ‖g‖ ≤ G) :
    retainedFraction Q g ∈ Icc (0:ℝ) 1 ∧
    ‖Q g‖ = ‖g‖*√(retainedFraction Q g) ∧ ‖Q g‖ ≤ G*√(retainedFraction Q g) ∧
    G*√(retainedFraction Q g) ≤ G := by
  have hp := (norm_nonneg _).trans hg
  by_cases hz : g = 0
  · simp [retainedFraction,hz,hp]
  rw [retainedFraction,if_neg hz]
  have h := norm_pos_iff.mpr hz
  have hle : ‖Q g‖^2/‖g‖^2 ≤ 1 := (div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ (norm_nonneg _) (hQ.contract g) 2)
  refine ⟨⟨by positivity,hle⟩,?_,HistoricalFormation.length hz hg,?_⟩
  · rw [sqrt_div (sq_nonneg _),sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _),
      mul_div_cancel₀ _ h.ne']
  exact mul_le_of_le_one_right hp (by simpa using sqrt_le_sqrt hle)

theorem filtered {e : ℝ} (hc : Ready J K δ r) (hg : ‖g‖ ≤ G)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : 0 ≤ L)
    (hy : |e| ≤ L/2*t^2*‖gate K r g‖^2) (i : I) :
    |t*J (gate K r g) i + e| ≤
      2*δ*G*√(retainedFraction (gate K r) g)+L/2*G^2*retainedFraction (gate K r) g := by
  have hm := compatibility hc.2.2.1 hg
  have hp := HistoricalFormation.prefixSafety ht hl ((norm_nonneg _).trans hc.1)
    hm.2.2.1 ((coord _ i).trans (hc.2.2.2.2 g)) hy
  rw [mul_pow,sq_sqrt hm.1.1] at hp
  linarith

theorem issuedNorm (he : ‖J-K‖ ≤ δ) (ha : ‖K-A‖ ≤ ξ)
    (hg : Gap J γ) (ht : 2*(δ+ξ) < γ)
    (hu : u = gate A (γ/2) g) (hv : ‖v-u‖ ≤ η) (hm : ‖J‖ ≤ M) :
    ‖J v‖ ≤ 2*(δ+ξ)*‖u‖+M*η := by
  have hp := J.le_of_opNorm_le hm (v-u)
  rw [map_sub] at hp
  have hl := (buffered he ha hg ht).2.2.2 g
  rw [← hu] at hl
  have hM := (norm_nonneg _).trans hm
  linarith [norm_sub_norm_le (J v) (J u), mul_le_mul_of_nonneg_left hv hM]

theorem issuedPrefix {e : ℝ} (he : ‖J-K‖ ≤ δ) (ha : ‖K-A‖ ≤ ξ)
    (hg : Gap J γ) (hs : 2*(δ+ξ) < γ)
    (hu : u = gate A (γ/2) g) (hv : ‖v-u‖ ≤ η) (hm : ‖J‖ ≤ M)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : 0 ≤ L)
    (hy : |e| ≤ L/2*t^2*‖v‖^2) (i : I) :
    |t*J v i+e| ≤ 2*(δ+ξ)*‖u‖+M*η+L/2*(‖u‖+η)^2 := by
  have hx := (coord (J v) i).trans (issuedNorm he ha hg hs hu hv hm)
  have hw : ‖v‖ ≤ ‖u‖+η := by linarith [norm_sub_norm_le v u]
  have ht2 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg ht.1]
  refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hx) (hy.trans ?_)
  calc
    _ ≤ L/2*1*(‖u‖+η)^2 := by gcongr
    _ = _ := by ring

/-- Prefix exposure of n repeats of all columns plus explicitly charged overhead.
    Each prefix can use different realized losses and credits. -/
theorem bill {n : ℕ} {a b k : ℝ} (probe write : Fin n → D → ℝ)
    (hp : ∀ i j, probe i j ≤ a) (hw : ∀ i j, write i j ≤ b)
    {over : ℝ} (ho : over ≤ k) :
    (∑ i, ∑ j, (probe i j + write i j))+over ≤ n*(Fintype.card D*(a+b))+k := by
  apply add_le_add _ ho
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : D, (a+b) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => add_le_add (hp i j) (hw i j)
    _ = _ := by simp [mul_add]

theorem affordable {τ : Type*} {n : ℕ} {e m wp ws wI wR : ℝ}
    (probe write : τ → Fin n → D → ℝ) (over credit : τ → ℝ)
    (hp : ∀ t i j, probe t i j ≤ wp) (hw : ∀ t i j, write t i j ≤ ws)
    (ho : ∀ t, over t ≤ wI+wR) (hc : ∀ t, 0 ≤ credit t)
    (he : m+n*(Fintype.card D*(wp+ws))+(wI+wR) < e) :
    ∀ t, m < e+credit t-((∑ i, ∑ j, (probe t i j+write t i j))+over t) :=
  fun i => HistoricalFormation.prefixFunding he
    (bill _ _ (hp i) (hw i) (ho i)) (hc i) rfl

theorem guarded {s loss rem n d overhead e : ℝ} (hc : Ready J K δ r)
    (hg : ‖g‖ ≤ G) (ht : t ∈ Icc (0:ℝ) 1) (hl : 0 ≤ L)
    (hy : |e| ≤ L/2*t^2*‖gate K r g‖^2) (i : I)
    (hs : n*d+overhead+2*δ*G+L/2*G^2 < s) (hL : loss ≤ n*d+overhead)
    (hrem : s-loss ≤ rem) :
    0 < rem ∧ 0 < rem+(t*J (gate K r g) i+e) := by
  have hd := (norm_nonneg _).trans hc.1
  have hm := compatibility hc.2.2.1 hg
  have hr := HistoricalFormation.slack hs hl hd (norm_nonneg _) (hm.2.2.1.trans hm.2.2.2) hL hrem
  have he := HistoricalFormation.prefixSafety ht hl hd (le_refl _)
    ((coord _ i).trans (hc.2.2.2.2 g)) hy
  constructor <;> linarith [abs_nonneg (t*J (gate K r g) i+e),(abs_le.mp he).1]

/-- Every further use can have a different pressure and path fraction. -/
theorem reused {τ : Type*} (hc : Ready J K δ r)
    (p : τ → V D) (t : τ → ℝ) (E S : τ → I → ℝ)
    (hp : ∀ a, ‖p a‖ ≤ G) (ht : ∀ a, t a ∈ Icc (0:ℝ) 1) (hl : 0 ≤ L)
    (hy : ∀ a i, |E a i| ≤ L/2*(t a)^2*‖gate K r (p a)‖^2)
    (hs : ∀ a i, 2*δ*G*√(retainedFraction (gate K r) (p a))+
       L/2*G^2*retainedFraction (gate K r) (p a) < S a i) :
    ∀ a i, 0 < S a i + (t a*J (gate K r (p a)) i+E a i) := by
  intro a i
  have he := filtered hc (hp a) (ht a) hl (hy a i) i
  linarith [(abs_le.mp he).1,hs a i]

theorem missedDebit :
    ∃ (s E p wI extra : ℝ), 0 < s ∧ p < s ∧ wI < E ∧ 0 ≤ extra ∧ s-p-extra ≤ 0 :=
  ⟨1,2,0,1,1,by norm_num⟩

end RenewableSelfRevision.HistoricalGradientAudit
