import RenewableSelfRevision.Joint.Law

/-! Identification of the pressure formula with the covariance and drift
expression. No density of a singular joint Gaussian is invoked. -/
noncomputable section
namespace RenewableSelfRevision.Joint
open Markov Markov.Law Coefficient Lower Filter Topology Real Finset
open scoped Classical InnerProductSpace
variable {S A ι E V : Type*} [Fintype S] [Fintype A] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
  (D : Set (ι → ℝ)) {γ : ℝ}

def covariance (g h : E →L[ℝ] ℝ) :=
  h (Q.scatter o (Q.correct o Y) (dir g))

def cross (z : V) (j : ι) := covariance Q o Y (priceMap P z) (ℓ j)
def markVariance (z : V) := covariance Q o Y (priceMap P z) (priceMap P z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem covariance_eval (g h : E →L[ℝ] ℝ) :
    covariance Q o Y g h =
      ∑ i, Q.weight o i * ∑ a, Q.p i a * (g (Q.correct o Y i a)*h (Q.correct o Y i a)) := by
  simp only [covariance,scatter,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul,dir_eval]

omit [MeasurableSpace E] [BorelSpace E] in
theorem drift_eval (g h : E →L[ℝ] ℝ) :
    h (Wiener.drift (lawMap Q o Y) g) = covariance Q o Y g h := by
  rw [covariance_eval,Wiener.drift_eval,Fintype.sum_prod_type,lawMap]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [driver_single,vector,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,
    ← sq,Real.sq_sqrt (mul_nonneg (Q.weight_pos o _).le (Q.nn _ _))]
  ring

def loss (m : ι → ℝ) := limUnder atTop (fun T => -log
  (Upper.survival (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) m T)/T)

theorem loss_tendsto (hg : Geometry D γ) (g : E →L[ℝ] ℝ) :
    Tendsto (fun T => -log (Upper.survival (ContinuousLinearMap.pi ℓ) D
      (lawMap Q o Y) (fun j => covariance Q o Y g (ℓ j)) T)/T) atTop
      (𝓝 (covariance Q o Y g g/2 - Upper.fullPressure (ContinuousLinearMap.pi ℓ)
        D (lawMap Q o Y) g)) := by
  have he : (fun j => covariance Q o Y g (ℓ j)) =
      (ContinuousLinearMap.pi ℓ) (Wiener.drift (lawMap Q o Y) g) :=
    funext fun j => (drift_eval Q o Y g (ℓ j)).symm
  have hv : covariance Q o Y g g = (Wiener.energy (lawMap Q o Y) g:ℝ) := by
    rw [lawMap,driver_energy,dir_eval]; rfl
  rw [he,hv]
  exact Upper.drift_loss_limit _ _ _ _ hg.down hg.nn hg.compact.isClosed hg.pos hg.box

theorem shift (hg : Geometry D γ) (z : V) :
    loss Q o Y ℓ D (cross Q o Y ℓ P z) - markVariance Q o Y P z/2 =
      -pressureAt Q o Y ℓ P D z := by
  unfold loss cross markVariance pressureAt
  rw [(loss_tendsto Q o Y ℓ D hg (priceMap P z)).limUnder_eq]
  ring

theorem formula (hg : Geometry D γ) :
    cost Q o Y P ℓ D = ⨆ z : V,
      loss Q o Y ℓ D (cross Q o Y ℓ P z) - markVariance Q o Y P z/2 := by
  simp_rw [shift Q o Y ℓ P D hg]
  unfold cost threshold
  have hb := pressure_lower_bound Q o Y ℓ P hg
  have hh : BddAbove (Set.range fun z => -pressureAt Q o Y ℓ P D z) := by
    refine ⟨-(⨅ z, pressureAt Q o Y ℓ P D z),?_⟩
    rintro _ ⟨z,rfl⟩
    exact neg_le_neg (ciInf_le hb z)
  apply le_antisymm
  · rw [neg_le]
    apply le_ciInf
    intro z
    rw [neg_le]
    exact le_ciSup hh z
  · exact ciSup_le fun z => neg_le_neg (ciInf_le hb z)

end RenewableSelfRevision.Joint
