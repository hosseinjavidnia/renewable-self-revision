import RenewableSelfRevision.PeriodAudit.Persistence
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

namespace Season
def biomass (d : Season) (x : V) (t : ℝ) :=
  d.linear x t 0 + d.linear x t 1
def population (d : Season) (x : V) (n : ℕ) (s : ℝ) :=
  d.biomass (d.turn ^ n *ᵥ x) s

variable (d : Season) {x : V} {t : ℕ → ℝ}
theorem sum_cont (x : V) : Continuous (d.biomass x) :=
  (d.line x 0).add (d.line x 1)

theorem rate (hx : base x) (ht : d.phase t) :
    (∀ᶠ n in atTop, 0 < d.population x n (t n)) ∧
    Tendsto (fun n => log (d.population x n (t n))/(n*d.T+t n)) atTop (𝓝 (index d.turn d.H)) := by
  obtain ⟨hl,hu,_⟩ := roots d.edge
  let f := d.biomass (head d.turn x)
  let g := d.biomass (tail d.turn x)
  have he (n : ℕ) : d.population x n (t n) =
      component (large d.turn) (small d.turn) (fun j => f (t j)) (fun j => g (t j)) n := by
    unfold population
    change d.linear _ _ 0 + d.linear _ _ 1 = _
    rw [d.top x t,d.top x t]
    simp only [component,f,g,biomass]
    ring
  obtain ⟨a,ha,hm⟩ := (isCompact_Icc (a:=0) (b:=d.T)).exists_isMinOn
    ⟨0,left_mem_Icc.mpr d.duration.le⟩ (d.sum_cont (head d.turn x)).continuousOn
  have hp := d.above (head_pos d.edge hx) ha.1
  have h0 : 0 < f a := add_pos (hp _) (hp _)
  obtain ⟨A,hA⟩ := d.bound ht f (d.sum_cont _)
  obtain ⟨B,hB⟩ := d.bound ht g (d.sum_cont _)
  have ha' (j : ℕ) : f a ≤ f (t j) ∧ f (t j) ≤ max A B :=
    ⟨hm (ht j),((le_abs_self _).trans (hA j)).trans (le_max_left _ _)⟩
  have hb' (j : ℕ) : |g (t j)| ≤ max A B := (hB j).trans (le_max_right _ _)
  have ht' (j : ℕ) : |t j| ≤ d.T := by rw [abs_of_nonneg (ht j).1]; exact (ht j).2
  simp_rw [he]
  refine ⟨?_,variantRate hl.le hu h0 ha' hb' d.duration ht'⟩
  filter_upwards [band hl.le hu h0 ha' hb'] with n hn
  have hr := hl.trans hu
  have hh := mul_pos (pow_pos hr n) (lt_of_lt_of_le (half_pos h0) hn.1)
  rwa [mul_add,div_pow,←mul_assoc,mul_div_cancel₀ _ (pow_ne_zero n hr.ne')] at hh

theorem competition {g : Season} {y : V} (hx : base x) (hy : base y)
    (ht : d.phase t) (hgt : g.phase t) (hs : g.H = d.H)
    {D : ℕ → ℝ} (hd : ∀ n, 0 < D n) :
    Tendsto (fun n => log ((d.population x n (t n)/D n) / (g.population y n (t n)/D n)) /
      (n*d.T+t n)) atTop (𝓝 (index d.turn d.H-index g.turn g.H)) := by
  obtain ⟨ha,hb⟩ := d.rate hx ht
  obtain ⟨hc,he⟩ := g.rate hy hgt
  rw [show g.T = d.T by rw [T,T,hs]] at he
  exact HistoricalFormation.Floquet.advantage ha hc hd hb he
end Season

end RenewableSelfRevision.PeriodAudit
