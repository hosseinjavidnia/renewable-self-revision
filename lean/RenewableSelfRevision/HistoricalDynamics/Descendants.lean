import RenewableSelfRevision.Sparse.Roots
import RenewableSelfRevision.HistoricalDynamics.Information

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Descendants
open Set Filter Topology Matrix Real Finset Sparse
variable {S : Type*} [Fintype S] (K : Matrix S S ℝ)

def step (f : S → ℝ) (i : S) := 1 - exp (-(K *ᵥ f) i)

def generation : ℕ → S → ℝ
  | 0 => fun _ => 1
  | n+1 => step K (generation n)

def survival (i : S) := ⨅ n, generation K n i

variable {K} (hk : NN K)
include hk

theorem mono {f g : S → ℝ} (h : f ≤ g) : step K f ≤ step K g := by
  intro i
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  exact neg_le_neg (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hk i j)))

theorem positive (n : ℕ) (i : S) : 0 ≤ generation K n i := by
  induction n generalizing i with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [generation,step]
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (sum_nonneg (fun j _ => mul_nonneg (hk i j) (ih j)))))

theorem anti (i : S) : Antitone (fun n => generation K n i) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  induction n generalizing i with
  | zero => exact sub_le_self _ (exp_pos _).le
  | succ n ih => exact mono hk ih i

theorem limit (i : S) : Tendsto (fun n => generation K n i) atTop (𝓝 (survival K i)) :=
  tendsto_atTop_ciInf (anti hk i) ⟨0,by rintro _ ⟨n,rfl⟩; exact positive hk n i⟩

theorem bounds (i : S) : survival K i ∈ Icc (0:ℝ) 1 :=
  ⟨ge_of_tendsto' (limit hk i) (fun n => positive hk n i),
   le_of_tendsto' (limit hk i) (fun n => anti hk i (Nat.zero_le n))⟩

theorem fixed : step K (survival K) = survival K := by
  funext i
  have ht : Tendsto (fun n => (K *ᵥ generation K n) i) atTop (𝓝 ((K *ᵥ survival K) i)) :=
    tendsto_finset_sum _ (fun j _ => (limit hk j).const_mul _)
  exact tendsto_nhds_unique
    (((Real.continuous_exp.tendsto _).comp ht.neg).const_sub 1) ((limit hk i).comp (tendsto_add_atTop_nat 1))

theorem below {w : S → ℝ} (h : ∀ i, w i ≤ 1) (hs : w ≤ step K w) : w ≤ survival K := by
  intro i
  apply ge_of_tendsto' (limit hk i)
  intro n
  induction n generalizing i with
  | zero => exact h _
  | succ n ih => exact (hs i).trans (mono hk ih i)

theorem maximum [Nonempty S] {ρ : ℝ} {v : S → ℝ} (hv : ∀ i, 0 < v i)
    (he : K *ᵥ v = ρ • v) :
    ∃ i, (∀ j, survival K j / v j ≤ survival K i / v i) ∧
      survival K i ≤ 1 - exp (-(ρ * survival K i)) := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => survival K j / v j) univ_nonempty
  have him := fun j => hi j (mem_univ j)
  refine ⟨i,him,?_⟩
  let c := survival K i / v i
  have hu : survival K ≤ c • v := fun j => (div_le_iff₀ (hv j)).mp (him j)
  have hh := mono hk hu i
  rw [fixed hk,step,Matrix.mulVec_smul,he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm, show c * v i = survival K i from div_mul_cancel₀ _ (hv i).ne'] at hh
  exact hh

theorem dies [Nonempty S] {ρ : ℝ} {v : S → ℝ} (hv : ∀ i, 0 < v i)
    (he : K *ᵥ v = ρ • v) (hr : ρ ≤ 1) (j : S) : survival K j = 0 := by
  obtain ⟨i,hi,hu⟩ := maximum hk hv he
  have hz : survival K i ≤ 0 := by
    by_contra! h
    have hh := mul_le_of_le_one_left h.le hr
    have ho : -(ρ*survival K i) ≠ 0 := by
      intro hh'
      rw [hh',exp_zero,sub_self] at hu
      exact h.not_ge hu
    linarith [add_one_lt_exp ho]
  have hm := hi j
  rw [div_le_div_iff₀ (hv j) (hv i)] at hm
  exact le_antisymm (le_of_mul_le_mul_right
    (by simpa using hm.trans (mul_nonpos_of_nonpos_of_nonneg hz (hv j).le)) (hv i))
    (bounds hk j).1

theorem subsolution {ρ : ℝ} {v : S → ℝ} (hv : ∀ i, 0 < v i)
    (he : K *ᵥ v = ρ • v) (hr : 1 < ρ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ j, ε * v j ≤ (ρ-1)/ρ) : ε • v ≤ survival K := by
  have hp : 0 < ρ := by linarith
  apply below hk
  · intro j
    exact (h j).trans ((div_le_iff₀ hp).mpr (by linarith))
  intro i
  rw [step,Matrix.mulVec_smul,he,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply]
  simp only [smul_eq_mul]
  let w := ε * v i
  have hw : 0 < w := mul_pos hε (hv i)
  have he' : w * ρ ≤ ρ - 1 := (le_div_iff₀ hp).mp (h i)
  rw [mul_left_comm ε ρ,exp_neg]
  change w ≤ 1 - (exp (ρ*w))⁻¹
  have hg : 0 < 1 + ρ*w := by positivity
  have hh := one_div_le_one_div_of_le hg
    (show 1+ρ*w ≤ exp (ρ*w) by linarith [add_one_le_exp (ρ*w)])
  rw [one_div,one_div] at hh
  apply le_trans _ (sub_le_sub_left hh 1)
  rw [le_sub_comm,← one_div,div_le_iff₀ hg]
  nlinarith [mul_le_mul_of_nonneg_left he' hw.le]

end RenewableSelfRevision.HistoricalDynamics.Descendants
