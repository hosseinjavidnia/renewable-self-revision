import RenewableSelfRevision.Routed.Reference
import RenewableSelfRevision.Service.Uniform

/-! Paid service, no imposed current. The uniform estimate is valid at
every integer length, with a single constant independent of all sufficiently
large capacities. -/
noncomputable section
namespace RenewableSelfRevision.Routed
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve Perron Perron.Block Real
open scoped Classical
variable {S A V : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V]
    (M : Block S A) (R : Routes M.eigen.law V) (o : S)

def chi := Service.chi (ContinuousLinearMap.pi (projection R o))
  (Lower.lawMap (R.lifted o) (R.start o) (vector R o))

theorem chi_positive (h : Critical M R o) : 0 < chi M R o := by
  obtain ⟨l,hl⟩ := h
  let j : CriticalLine R o := ⟨l.val,by rw [load_eq]; exact hl,l.property⟩
  have hp := Joint.strict (R.lifted o) (R.start o) (vector R o) (critical R o)
    (projection R o) (0 : Vec (CriticalLine R o) →L[ℝ] ℝ)
    Service.box_geometry (fun _ _ _ => rfl) (actually_circulates R o ⟨j⟩)
  have he : threshold (R.lifted o) (R.start o) (vector R o) (projection R o)
      (0 : Vec (CriticalLine R o) →L[ℝ] ℝ) (Service.box _) = -chi M R o :=
    Service.trivial_price _ _
  rw [he] at hp
  exact neg_neg_iff_pos.mp hp

theorem lower_reference (h : Passing M R o) : LowerService M R o (chi M R o) := by
  intro r hr
  have hn : ∀ l, load R o l ≤ 0 := fun l => by rw [load_eq]; exact h.2 l
  obtain ⟨c,hc,hl⟩ := Service.uniform_lower (R.lifted o) (R.start o) (vector R o)
    (surplus R o) (critical R o) (projection R o) (paid R o)
    (vector_center R o) (surplus_mean R o) (fun _ _ _ => rfl) (paid_lower R o h.1 hn) hr
  exact ⟨c,hc,hl.mono (fun _ hh n => hh n (R.start o))⟩

theorem upper_reference (h : Critical M R o) : UpperService M R o (chi M R o) := by
  intro r hr
  have hq := lt_min hr (neg_neg_of_pos (chi_positive M R o h))
  obtain ⟨c,hc,hu⟩ := Service.uniform_upper (R.lifted o) (R.start o) (vector R o)
    (ContinuousLinearMap.pi (projection R o)) (paid R o)
    (vector_center R o) (paid_upper R o) (min_le_right r 0) hq
  have hc' := zero_lt_one.trans_le hc
  refine ⟨c,hc',?_⟩
  filter_upwards [hu] with B hb
  intro n
  exact (hb n (R.start o)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_left r 0) (sq_nonneg _))
      (Nat.cast_nonneg _))) hc'.le)

theorem service_criterion :
    IsLUB ((fun B => factor (survival M R o B)) '' Set.Ici 0) M.eigen.root ↔ Passing M R o :=
  criterion_of_critical_lower M R o
    (fun h _ => service_suffices M R o (lower_reference M R o h))

theorem critical_case (h : Passing M R o) (hc : Critical M R o) :
    0 < chi M R o ∧
    Tendsto (fun B => B^2 * log (M.eigen.root / factor (survival M R o B)))
      atTop (𝓝 (chi M R o)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ B in atTop, ∀ n : ℕ,
      C⁻¹ * exp (-((chi M R o+δ)/B^2)*n) ≤ survival M R o B n / M.eigen.root^n ∧
      survival M R o B n / M.eigen.root^n ≤ C * exp (-((chi M R o-δ)/B^2)*n) := by
  have hl := lower_reference M R o h
  have hu := upper_reference M R o hc
  exact ⟨chi_positive M R o hc,physical_critical_limit M R o h.1 hl hu,
    fun _ => physical_critical M R o h.1 hl hu⟩

end RenewableSelfRevision.Routed
