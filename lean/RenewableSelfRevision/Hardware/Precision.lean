import RenewableSelfRevision.Hardware.ClockPlan

open Real Set Filter Topology RenewableSelfRevision.Learning
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- All-compatible enclosure for a fixed number of productive marks and
the indicated identical timer buckets. Use the actual bucket, not its midpoint. -/
def jointBox (s L δ u v : ℝ) (n m : ℕ) :=
  {z : ℝ × ℝ | ∃ a ∈ Icc (n*u) (n*v), ∃ x ∈ rates s L n a, ∃ q ∈ Icc (0:ℝ) 1,
    |q-m/n| ≤ radius δ n / 2 ∧ z = (x,x*q)}

def pathMass (k b u v : ℝ) (n m : ℕ) :=
    (repair k b v - repair k b u)^m * (repair b k v - repair b k u)^(n-m)

variable {r₀ R L δ ε : ℝ}

/-- Select the clock tilt, sample count, timer resolution and timeout
before seeing either physical rate. On each admissible positive-rate
pair some finite supported word attains the requested precision. -/
theorem planned (hr : 0 < r₀) (hR : r₀ ≤ R) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ (s : ℝ) (n D J : ℕ), 0 < s ∧ 0 < n ∧ 0 < D ∧ 0 < J ∧
    ∀ k b : ℝ, 0 < k → 0 < b → k+b ∈ Icc r₀ R →
      ∃ (m j : ℕ), m ≤ n ∧ j+1 ≤ J ∧
        let u := bucket D j
        let v := bucket D (j+1)
        let Q := jointBox s L δ u v n m
        0 < pathMass k b u v n m ∧ (k+b,k) ∈ Q ∧
        ∀ z ∈ Q, |z.1-(k+b)| < ε ∧ |z.2-k| < ε := by
  have hP := hr.trans_le hR
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/4)
    (show 0 < ε/(10*R) by positivity))
  obtain ⟨hu,he'⟩ := lt_min_iff.mp hs'
  rw [lt_div_iff₀ (by positivity)] at he'
  have hradius := (radius_tends hd.1 hd.2).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/(2*R) by positivity))
  obtain ⟨n,hn,hn',hn''⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L/s^2))).and hradius)).exists
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : L ≤ s^2*n := by rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp hn'
  have hsml := (lt_div_iff₀ (show 0 < 2*R by positivity)).mp hn''
  obtain ⟨D,hD⟩ := exists_nat_gt (R/s)
  have hD' : R < s*D := by rw [mul_comm]; exact (div_lt_iff₀ hs).mp hD
  have hp := pos_of_mul_pos_right (hP.trans hD') hs.le
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*D/r₀)
  have hJ' : (0:ℝ) < J := (show 0 < (2*D:ℝ)/r₀ by positivity).trans hJ
  refine ⟨s,n,D,J,hs,by omega,by exact_mod_cast hp, by exact_mod_cast hJ',?_⟩
  intro k b hk hb hkb
  have hk' := add_pos hk hb
  obtain ⟨j,⟨_,hj⟩,ht,hbkt⟩ := timer hs hu.le hk' (hkb.2.trans hD'.le)
  have hj' : j+1 ≤ J := by
    have hu' := (hbkt _ ⟨hj.le,le_rfl⟩).2
    rw [bucket,mul_div_assoc',div_le_iff₀ hp] at hu'
    have h1 := mul_le_mul_of_nonneg_right hkb.1 (Nat.cast_nonneg (α:=ℝ) (j+1))
    have h2 := (div_lt_iff₀ hr).mp hJ
    have h3 : ((j+1:ℕ):ℝ)*r₀ ≤ J*r₀ := by nlinarith
    exact_mod_cast (mul_le_mul_iff_left₀ hr).mp h3
  have hm : k/(k+b) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hk').mpr (by linarith)⟩
  obtain ⟨m,hm',hmq⟩ := fitting hm hd hn
  refine ⟨m,j,hm',hj',mul_pos (pow_pos (bucket_chance hk hb hj) _)
    (pow_pos (bucket_chance hb hk hj) _),?_,?_⟩
  · have h : (n:ℝ)/(k+b) ∈ Icc (n*bucket D j) (n*bucket D (j+1)) := by
      rw [show (n:ℝ)/(k+b) = n*(1/(k+b)) by ring]
      exact ⟨mul_le_mul_of_nonneg_left ht.1 hn0.le, mul_le_mul_of_nonneg_left ht.2 hn0.le⟩
    exact ⟨_,h,_,included hs hk' hn0 hL,_,hm,hmq,by rw [mul_div_cancel₀ _ hk'.ne']⟩
  rintro z ⟨a,ha,x,hx,q,hq,hq',rfl⟩
  have hr' := narrow hs hu.le hn0 hc hk' (measured_exposure s _ _ hbkt ha) hx
  have hl : |q-k/(k+b)| ≤ radius δ n := by
    exact (abs_sub_le q ((m:ℝ)/n) _).trans (by linarith [abs_sub_comm (k/(k+b)) ((m:ℝ)/n)])
  have he1 := mul_le_mul_of_nonneg_left hkb.2 hs.le
  have he2 := mul_le_mul_of_nonneg_right hkb.2 (show 0 ≤ radius δ n from sqrt_nonneg _)
  have hprod := product hr' hl hk'.le hq
  rw [mul_div_cancel₀ _ hk'.ne'] at hprod
  exact ⟨by dsimp;linarith,by dsimp;linarith⟩

end RenewableSelfRevision.Hardware
