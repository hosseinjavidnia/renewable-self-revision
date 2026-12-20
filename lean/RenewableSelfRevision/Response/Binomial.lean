import RenewableSelfRevision.Response.Rotation
noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
namespace Cycles

def atom (p : ℝ) (n k : ℕ) := p^k*(1-p)^(n-k)
def mass (p : ℝ) (n k : ℕ) := atom p n k * n.choose k
def weight (p : ℝ) {n : ℕ} (S : Finset (Fin n)) := atom p n S.card

theorem binomial_total (p : ℝ) (n : ℕ) : ∑ k ∈ range (n+1), mass p n k = 1 := by
  simpa only [mass,atom,show p+(1-p)=1 by ring,one_pow] using (add_pow p (1-p) n).symm

theorem independent (p : ℝ) {n : ℕ} (S : Finset (Fin n)) :
    weight p S = ∏ i : Fin n, if i ∈ S then p else 1-p := by
  rw [prod_ite,prod_const,prod_const]
  have ha : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have hb : Finset.univ.filter (fun i => ¬ i ∈ S) = Sᶜ := by ext; simp
  rw [ha,hb,card_compl,Fintype.card_fin]
  rfl

theorem total (p : ℝ) (n : ℕ) : ∑ S : Finset (Fin n), weight p S = 1 := by
  have he : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.univ : Finset (Fin n)).powerset := by ext; simp
  rw [he,sum_powerset,card_univ,Fintype.card_fin,←binomial_total p n]
  apply sum_congr rfl
  intro i _
  simpa [nsmul_eq_mul,weight,mass,mul_comm] using
    sum_powersetCard i (Finset.univ : Finset (Fin n)) (atom p n)

def q := (17:ℝ)/25

theorem ratio {n j : ℕ} (hj : j < n) :
    mass q n (j+1) * ((j+1)*(1-q)) = mass q n j * ((n-(j:ℝ))*q) := by
  have he : (n.choose (j+1) : ℝ) * (j+1) = n.choose j * ((n:ℝ)-j) := by
    have hh := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n j)
    simpa [Nat.cast_sub hj.le] using hh
  unfold mass atom
  rw [pow_succ,show n-j=n-(j+1)+1 by omega,pow_succ]
  linear_combination q^j*q*(1-q)^(n-(j+1))*(1-q)*he

theorem mode {k n j : ℕ} (h : 25*k=17*n) (hj : j ≤ n) :
    mass q n j ≤ mass q n k := by
  have hh : (25:ℝ)*k = 17*n := by exact_mod_cast h
  have hw (i : ℕ) : 0 ≤ mass q n i := by
    unfold mass atom q
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by norm_num) _)) (by positivity)
  have hc : 0 < 1-q := by norm_num [q]
  by_cases hk : j ≤ k
  · have hu : ∀ i ≥ j, i ≤ k → mass q n j ≤ mass q n i := by
      intro i hi
      induction i,hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hi ih =>
        intro hik
        apply (ih (by omega)).trans
        apply le_of_mul_le_mul_right _ (show (0:ℝ) < (i+1)*(1-q) by positivity)
        rw [ratio (by omega)]
        apply mul_le_mul_of_nonneg_left _ (hw _)
        have hle : (i:ℝ)+1 ≤ k := by exact_mod_cast hik
        unfold q
        linarith
    exact hu k hk le_rfl
  have hk' : k ≤ j := by omega
  clear hk
  induction j,hk' using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans _ (ih (by omega))
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (i+1)*(1-q) by positivity)
    rw [ratio (by omega)]
    apply mul_le_mul_of_nonneg_left _ (hw _)
    have hle : (k:ℝ) ≤ i := by exact_mod_cast hi
    unfold q
    linarith

theorem mode_lower {k n : ℕ} (h : 25*k=17*n) :
    1 ≤ ((n:ℝ)+1)*mass q n k := by
  have hh := sum_le_sum (s:=range (n+1)) fun j hj => mode h
    (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa [binomial_total,nsmul_eq_mul] using hh


def p := (7:ℝ)/10
def info := q*log (q/p)+(1-q)*log ((1-q)/(1-p))

theorem info_exact : exp (100*info) = (q/p)^68*((1-q)/(1-p))^32 := by
  rw [show 100*info = (68:ℕ)*log (q/p)+(32:ℕ)*log ((1-q)/(1-p)) by
    unfold info q; norm_num;ring,exp_add,exp_nat_mul,exp_nat_mul,
    exp_log (by norm_num [p,q]),exp_log (by norm_num [p,q])]

/-- Sufficient direct rational comparison, avoiding an approximate logarithm. -/
theorem info_bound : info ≤ (2/100:ℝ)^2/(42/100) := by
  have hh : exp (100*info) ≤ exp ((16:ℕ)*((2/21)/16)) := by
    rw [info_exact,exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (2/21)/16+1)
      (add_one_le_exp _) 16)
    norm_num [p,q]
  have he := exp_le_exp.mp hh
  norm_num at he
  linarith

theorem swap {k n : ℕ} (h : 25*k=17*n) :
    exp (-(n*info)) * atom q n k = atom p n k := by
  have hk : k ≤ n := by omega
  have hh : 25*(k:ℝ)=17*n := by exact_mod_cast h
  have he : n*info = (k:ℝ)*log (q/p) + ((n-k:ℕ):ℝ)*log ((1-q)/(1-p)) := by
    rw [Nat.cast_sub hk]
    unfold info q
    linarith [congrArg (fun x => x*log (17/25/p)) hh,
      congrArg (fun x => x*log ((1-17/25)/(1-p))) hh]
  rw [he,exp_neg,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by norm_num [p,q]),
    exp_log (by norm_num [p,q])]
  unfold atom
  rw [div_pow,div_pow]
  have hq : 0 < 1-q := by norm_num [q]
  have hq' : 0 < q := by norm_num [q]
  have hp : 0 < 1-p := by norm_num [p]
  have hp' : 0 < p := by norm_num [p]
  field_simp



open Assay MeasureTheory

def missed (n : ℕ) [NeZero n] :=
  (Finset.univ : Finset (Finset (Fin n))).filter fun S => ∀ k ≤ n,
    evidence (score S k) k (1/20) < 1 / cutoff n ∧
    formula 1 k (score S k) < 1 / cutoff n

theorem missed_lower {k n : ℕ} [NeZero n] (h : 25*k=17*n) :
    exp (-(n*info)) / (n*(n+1)) ≤ ∑ S ∈ missed n, weight p S := by
  have hh : good n k ⊆ missed n := by
    intro S hS
    exact mem_filter.mpr ⟨mem_univ _,fun _ hk =>
      neither S (mem_filter.mp hS).2 hk zero_lt_one⟩
  have ha (j : ℕ) : 0 ≤ atom p n j := by
    unfold atom p
    exact mul_nonneg (by positivity) (pow_nonneg (by norm_num) _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hh (f:=weight p) (fun _ _ _ => ha _))
  have hg : ∑ S ∈ good n k, weight p S = ∑ _S ∈ good n k, atom p n k := by
    refine sum_congr rfl fun S hS => ?_
    rw [weight,(mem_powersetCard.mp (mem_filter.mp hS).1).2]
  have hpos : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [hg,sum_const,nsmul_eq_mul,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (mode_lower h) (exp_pos (-(n*info))).le
  have hr : (n.choose k:ℝ) ≤ n*(good n k).card := by exact_mod_cast rotated_count h
  have hu := mul_le_mul_of_nonneg_right hr (ha k)
  have hc := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ n+1 by positivity)
  unfold mass at he
  rw [←swap h] at hc ⊢
  linarith

theorem larger {n : ℝ} (hn : 12*5000^3 < n) :
    exp (-(n*(1/10)^2/8)) < exp (-(n*info)) / (n*(n+1)) := by
  have hp : 1 < n := by linarith
  have hb : 0 < n := by linarith
  have hh : n*(n+1) < exp (n/5000) := by
    apply lt_of_lt_of_le _ (pow_div_factorial_le_exp _ (by positivity) 3)
    norm_num [Nat.factorial]
    linarith [mul_lt_mul_of_pos_right hn (sq_pos_of_pos hb),mul_lt_mul_of_pos_left hp hb]
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hh (exp_pos _))
  rw [←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left info_bound hb.le]

theorem enough (n : ℕ) :
    8*log (1/cutoff n)/(1/10)^2 ≤ n ∧
    32/(3*(1/10)^2)*(log (2/cutoff n)+log (1/(half 1).real (band (1/10)))) ≤ n
      ↔ 80000/3*(log 2+log (1/(half 1).real (band (1/10)))) ≤ n := by
  rw [cutoff,one_div,log_inv,log_exp,log_div (by norm_num) (by positivity),log_exp]
  norm_num
  exact ⟨fun h => by linarith [h.2],fun h => ⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],
    by linarith⟩⟩

theorem failure :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], 100 ∣ n →
      8*log (1/cutoff n)/(1/10)^2 ≤ n ∧
      32/(3*(1/10)^2)*(log (2/cutoff n)+log (1/(half 1).real (band (1/10)))) ≤ n ∧
      exp (-(n*(1/10)^2/8)) < ∑ S ∈ missed n, weight p S := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (12*5000^3:ℝ)), tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (80000/3*(log 2+log (1/(half 1).real (band (1/10))))))] with n hn hi
  intro inst hn'
  have he := (enough n).mpr hi
  obtain ⟨m,hm⟩ := hn'
  have hj : 25*(68*m) = 17*n := by rw [hm];ring
  exact ⟨he.1,he.2,(larger hn).trans_le (missed_lower hj)⟩



def tv (n : ℕ) (u v : ℝ) :=
  ∑ S : Finset (Fin n), |weight u S-weight v S|/2

theorem finite_tv (n : ℕ) :
    Tendsto (fun δ : ℝ => tv n (1/2+δ) (1/2)) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun δ : ℝ => tv n (1/2+δ) (1/2)) := by
    unfold tv weight atom
    fun_prop
  simpa [tv] using hc.tendsto 0

theorem finite_ceiling (n : ℕ) {α ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1/2 ∧
      ∀ R : Finset (Fin n) → ℝ, (∀ S, R S ∈ Set.Icc 0 1) →
        (∑ S, weight (1/2) S * R S) ≤ α → (∑ S, weight (1/2+δ) S * R S) < α+ε := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    mem_nhdsWithin_of_mem_nhds ((finite_tv n).eventually (gt_mem_nhds he))] with δ hd ht
  refine ⟨le_of_lt hd,fun R hr hb => ?_⟩
  have hh : ∑ S : Finset (Fin n),
      ((weight (1/2+δ) S-weight (1/2) S)*(R S-1/2)) ≤ tv n (1/2+δ) (1/2) := by
    refine sum_le_sum (fun S _ => ?_)
    rw [div_eq_mul_inv |weight (1/2+δ) S - weight (1/2) S|]
    by_cases hz : 0 ≤ weight (1/2+δ) S - weight (1/2) S
    · rw [abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_left (by linarith [(hr S).2]) hz
    rw [abs_of_neg (not_le.mp hz),neg_mul,← mul_neg]
    exact mul_le_mul_of_nonpos_left (by linarith [(hr S).1]) (not_le.mp hz).le
  simp only [sub_mul,mul_sub,sum_sub_distrib,←sum_mul,total] at hh
  change tv n (1/2+δ) (1/2) < ε at ht
  linarith


end Cycles
end RenewableSelfRevision.Response

