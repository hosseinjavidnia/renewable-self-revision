import RenewableSelfRevision.Founding.Reduction
import RenewableSelfRevision.Entry.Clock
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Real
open scoped Topology

/-- No lower bound uniform in capacity is required on a cost paid
once. This lemma does not commute the time and capacity limits. -/
theorem Estimates.founding {Z : Experiment} {r c : ℝ} (h : Estimates Z r c)
    {p : ℝ → ℝ} (hp : ∀ᶠ B in atTop, 0 < p B) :
    Estimates (fun B ε n => p B*Z B ε n) r c := by
  have hc : Clock (fun n => n) := by simpa using Clock.delay 0
  constructor
  · filter_upwards [h.mono,hp] with B he hf
    exact fun ε η ha hb n => mul_le_mul_of_nonneg_left (he ε η ha hb n) hf.le
  · intro a ha
    obtain ⟨b,hb,hl⟩ := exists_between ha
    filter_upwards [h.upper b hb,hp,eventually_gt_atTop 0] with B he hf hg
    have hh := upper_price hc (Cost.constant hf)
      (add_lt_add_left (div_lt_div_of_pos_right hl (sq_pos_of_pos hg)) r)
    filter_upwards [he] with ε hε
    filter_upwards [hε,hh] with n hn hm
    exact (mul_le_mul_of_nonneg_left hn hf.le).trans hm
  intro a ha
  obtain ⟨b,hb,hl⟩ := exists_between ha
  filter_upwards [h.lower b hl,hp,eventually_gt_atTop 0] with B he hf hg
  have hh := lower_price hc (Cost.constant hf)
    (add_lt_add_left (div_lt_div_of_pos_right hb (sq_pos_of_pos hg)) r)
  filter_upwards [he] with ε hε
  filter_upwards [hε,hh] with n hn hm
  exact hm.trans (mul_le_mul_of_nonneg_left hn hf.le)

end RenewableSelfRevision.Entry
