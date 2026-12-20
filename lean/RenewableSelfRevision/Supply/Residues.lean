import RenewableSelfRevision.Supply.Common

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset PowerSeries Matrix Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Matrix S S ℝ) (ν : S → ℝ)

def principal (t : ℕ) := ∑' n, coeff n ((1-X)^chain K ν * age K ν t)
def residue (t : ℕ) := principal K ν t /
  ((periodLcm K ν:ℝ)^(exponent K ν)*(exponent K ν).factorial)
def comparisonTerm (k : ℕ) (v : ℝ) (n : ℕ) := (1+(n:ℝ))^k * v^n
def quotient (n : ℕ) := survival K ν n / comparisonTerm (exponent K ν) (rootprice K ν) n

variable {K ν} {d : ℕ}

theorem residue_pos (nn : NN K) (hr : 0 < rootprice K ν) (hu : 0 ≤ ν) (t : ℕ) :
    0 < residue K ν t := by
  obtain ⟨c,hc,h⟩ := positive_age nn hr hu t
  have hd := lcm_positive nn hr
  rw [residue,principal,HasSum.tsum_eq h]
  positivity

theorem affine_limit (hd : 0 < d) (t : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)/(1+((d*n+t:ℕ):ℝ))) atTop (𝓝 (1/(d:ℝ))) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right one_pos.le) tendsto_natCast_atTop_atTop
  have hh := ((hn.const_div_atTop (1+(t:ℝ)-d)).add_const (d:ℝ))
  rw [zero_add] at hh
  apply (tendsto_const_nhds.div hh (by positivity)).congr'
  filter_upwards with n
  simp only [Pi.div_apply]
  push_cast
  rw [one_div,show (1+(t:ℝ)-d)/(n+1)+d =
    (1+((d:ℝ)*n+t))/(n+1) by field_simp; ring,inv_div]

theorem residue_limit (nn : NN K) (hr : 0 < rootprice K ν) (t : ℕ) :
    Tendsto (fun n => quotient K ν (periodLcm K ν*n+t)) atTop (𝓝 (residue K ν t)) := by
  obtain ⟨c,h⟩ := signed_age nn hr t
  have he : principal K ν t = c := HasSum.tsum_eq h
  have hp : chain K ν = exponent K ν + 1 := by
    have := chain_positive hr
    unfold exponent
    omega
  rw [hp] at h
  have hd := lcm_positive nn hr
  have hh := h.limit.mul ((affine_limit hd t).pow (exponent K ν))
  rw [show c / ((exponent K ν).factorial:ℝ) * (1 / (periodLcm K ν:ℝ)) ^ exponent K ν =
      residue K ν t by rw [residue,he,div_pow,one_pow]; field_simp] at hh
  apply hh.congr'
  filter_upwards with n
  rw [age_coeff,quotient,comparisonTerm,div_pow]
  field_simp

omit [DecidableEq S] [Fintype S] in
theorem sample_cofinal (hd : 0 < d) (t : ℕ) :
    Tendsto (fun n : ℕ => d*n+t) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hd).trans
    (Nat.le_add_right _ _)) tendsto_id

theorem all_late {P : ℕ → Prop} (hd : 0 < d)
    (h : ∀ t : Fin d, ∀ᶠ n : ℕ in atTop, P (d*n+t.val)) : ∀ᶠ n in atTop, P n := by
  have hh := eventually_all.mpr h
  have ht : Tendsto (fun n : ℕ => n/d) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (d*b)] with n hn
    exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  filter_upwards [ht.eventually hh] with n hn
  simpa [Nat.div_add_mod] using hn ⟨n%d,Nat.mod_lt _ hd⟩

end RenewableSelfRevision.Supply
